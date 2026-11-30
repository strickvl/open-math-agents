import OMAStatements.S_mo_379086

namespace OMA.S_mo_379086

namespace DieStopped
noncomputable section
open Filter Finset
open scoped Topology

/-- The die outcomes are 1 through n inclusive. -/
def uniform (n : ℕ) (f : ℕ → ℝ) : ℝ := (∑ i ∈ range n, f (i+1))/(n:ℝ)





/-- Expected terminal observable after N independent rolls, with zero absorbing. -/
def eval (n k : ℕ) (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0,s => f s
  | N+1,s => uniform n (fun x => eval n k f N (move k s x))

/-- Each active roll pays w(x); inactive rolls pay zero. -/
def reward (n k : ℕ) (w : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0,_ => 0
  | N+1,s => uniform n (fun x => alive s*w x + reward n k w N (move k s x))

def time (n k N s : ℕ) := reward n k (fun _ => 1) N s
def dollars (n k N s : ℕ) := reward n k (gain k) N s


private theorem avg_add (n : ℕ) (f g : ℕ → ℝ) :
    uniform n (fun x => f x+g x) = uniform n f + uniform n g := by
  simp [uniform,sum_add_distrib,add_div]

private theorem avg_mul (n : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    uniform n (fun x => c*f x) = c*uniform n f := by
  simp only [uniform,←mul_sum]; ring

private theorem avg_const {n : ℕ} (hn : 0<n) (c : ℝ) : uniform n (fun _ => c) = c := by
  have h : (n:ℝ)≠0 := by positivity
  simp [uniform,h]

private theorem avg_mono {n : ℕ} (f g : ℕ → ℝ) (h : ∀ x, 1≤x → x≤n → f x≤g x) :
    uniform n f ≤ uniform n g := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact sum_le_sum fun i hi => h (i+1) (by omega) (by simpa using hi)

private theorem sum_initial (n : ℕ) :
    2*(∑ i ∈ range n, ((i+1:ℕ):ℝ))=(n:ℝ)*(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    push_cast at *
    linarith only [ih]

theorem mean_gain {n k : ℕ} (hk : k≤n) : uniform n (gain k)=drift n k := by
  have hcut : (range n).filter (fun i => i+1≤k) = range k := by
    ext i; simp; omega
  have h (i : ℕ) : gain k (i+1) =
      2*(if i+1≤k then ((i+1:ℕ):ℝ) else 0) - ((i+1:ℕ):ℝ) := by
    unfold gain; split_ifs <;> ring
  simp only [uniform,h,sum_sub_distrib,←mul_sum,←sum_filter,hcut,drift]
  have h₁ := sum_initial k
  have h₂ := sum_initial n
  by_cases hz : n=0
  · simp [hz]
  have hp : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hz
  field_simp
  linarith

theorem reward_identity {n : ℕ} (hn : 0<n) (k : ℕ) (w : ℕ → ℝ) (N s : ℕ) :
    reward n k w N s = uniform n w * time n k N s := by
  induction N generalizing s with
  | zero => simp [reward,time]
  | succ N ih =>
    simp only [time,reward,mul_one,avg_add,avg_mul,avg_const hn]
    rw [show (fun x => reward n k w N (move k s x)) =
      (fun x => uniform n w * reward n k (fun _ => 1) N (move k s x)) by funext x; exact ih _,
      avg_mul]
    ring

theorem dollars_identity {n k : ℕ} (hn : 0<n) (hk : k≤n) (N s : ℕ) :
    dollars n k N s = drift n k * time n k N s := by
  exact (reward_identity hn k (gain k) N s).trans (by rw [mean_gain hk])

theorem drift_pos {n k : ℕ} (hn : 0<n) :
    0<drift n k ↔ n*(n+1)<2*k*(k+1) := by
  rw [drift,div_pos_iff_of_pos_right (by positivity),sub_pos]
  exact_mod_cast Iff.rfl


private theorem time_step {n : ℕ} (hn : 0<n) (k N s : ℕ) :
    time n k (N+1) s = alive s + uniform n (fun x => time n k N (move k s x)) := by
  simp only [time,reward,mul_one,avg_add,avg_const hn]

private theorem avg_nonneg {n : ℕ} (hn : 0<n) (f : ℕ → ℝ)
    (hf : ∀ x, 0≤f x) : 0 ≤ uniform n f := by
  rw [← avg_const hn 0]
  exact avg_mono _ _ (fun x _ _ => hf x)

private theorem live_nonneg (s : ℕ) : 0≤alive s := by
  unfold alive; split <;> norm_num

private theorem eval_nonneg {n : ℕ} (hn : 0<n) (k : ℕ) (f : ℕ → ℝ)
    (hf : ∀ x, 0≤f x) (N s : ℕ) : 0 ≤ eval n k f N s := by
  induction N generalizing s with
  | zero => exact hf _
  | succ N ih => exact avg_nonneg hn _ (fun x => ih (move k s x))

private theorem time_nonneg {n : ℕ} (hn : 0<n) (k N s : ℕ) : 0 ≤ time n k N s := by
  induction N generalizing s with
  | zero => simp [time,reward]
  | succ N ih => rw [time_step hn]; exact add_nonneg (live_nonneg _) (avg_nonneg hn _ (fun _ => ih _))

theorem time_pos {n : ℕ} (hn : 0<n) (k N s : ℕ) : 0 < time n k (N+1) (s+1) := by
  rw [time_step hn]
  simpa [alive] using add_pos_of_pos_of_nonneg zero_lt_one
      (avg_nonneg hn _ (fun x => time_nonneg hn k N (move k (s+1) x)))

theorem dollars_pos {n k : ℕ} (hn : 0<n) (hk : k≤n) (N s : ℕ) :
    0 < dollars n k (N+1) (s+1) ↔ n*(n+1)<2*k*(k+1) := by
  rw [dollars_identity hn hk,mul_pos_iff_of_pos_right (time_pos hn _ _ _),drift_pos hn]

private theorem time_increment {n : ℕ} (hn : 0<n) (k N s : ℕ) :
    time n k (N+1) s = time n k N s + eval n k alive N s := by
  induction N generalizing s with
  | zero =>
    rw [time_step hn]
    simp [time,reward,eval,uniform]
  | succ N ih =>
    calc
      _ = alive s + uniform n (fun x => time n k (N+1) (move k s x)) := time_step hn _ _ _
      _ = alive s + uniform n (fun x => time n k N (move k s x) + eval n k alive N (move k s x)) :=
        by simp_rw [ih]
      _ = _ := by rw [avg_add, time_step hn]; simp only [eval]; ring

theorem time_eq_survival_sum {n : ℕ} (hn : 0<n) (k N s : ℕ) :
    time n k N s = ∑ j ∈ range N, eval n k alive j s := by
  induction N with
  | zero => simp [time,reward]
  | succ N ih => rw [time_increment hn,sum_range_succ,ih]

private theorem mean_children_ge_one {n k : ℕ} (hk : k<n) :
    1 ≤ uniform n (fun x => (children k x : ℝ)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  have h := (single_le_sum (s:=range (m+1)) (f:=fun i => (children k (i+1):ℝ))
    (fun i _ => Nat.cast_nonneg _) (self_mem_range_succ m))
  simp only [children,if_neg (by omega : ¬m+1≤k)] at h
  apply (le_div_iff₀ (by positivity : 0 < ((m+1:ℕ):ℝ))).mpr
  simpa only [one_mul,children] using h

private theorem move_submartingale {n k : ℕ} (hk : k<n) (s : ℕ) :
    (s:ℝ) ≤ uniform n (fun x => (move k s x : ℝ)) := by
  have hn : 0<n := by omega
  cases s with
  | zero => simp [move,uniform]
  | succ s =>
    simp only [move,Nat.cast_add,Nat.cast_one,avg_add,avg_const hn]
    linarith [mean_children_ge_one hk]

private theorem eval_counter_ge {n k : ℕ} (hk : k<n) (N s : ℕ) :
    (s:ℝ) ≤ eval n k (fun t => (t:ℝ)) N s := by
  induction N generalizing s with
  | zero => exact le_rfl
  | succ N ih => exact (move_submartingale hk s).trans (avg_mono _ _ (fun x _ _ => ih _))

private theorem move_le (k s x : ℕ) : move k s x ≤ s+x := by
  cases s with
  | zero => simp [move]
  | succ s => simp [move,children]; split <;> omega

theorem eval_counter_upper {n : ℕ} (hn : 0<n) (k N s : ℕ) :
    eval n k (fun t => (t:ℝ)) N s ≤ ((s:ℝ)+n*N)*eval n k alive N s := by
  induction N generalizing s with
  | zero => cases s <;> simp [eval,alive]
  | succ N ih =>
    rw [eval,eval,←avg_mul]
    apply avg_mono
    intro x hx hxn
    apply (ih _).trans
    apply mul_le_mul_of_nonneg_right _ (eval_nonneg hn k alive live_nonneg _ _)
    have h : (move k s x:ℝ) ≤ (s:ℝ)+n := by exact_mod_cast (move_le k s x).trans (by omega)
    push_cast
    linarith

theorem survival_lower {n k : ℕ} (hk : k<n) (N : ℕ) :
    1/(1+(n:ℝ)*N) ≤ eval n k alive N 1 := by
  have h := (eval_counter_ge hk N 1).trans (eval_counter_upper (by omega) k N 1)
  simp only [Nat.cast_one] at h
  exact (div_le_iff₀ (by positivity)).mpr (by linarith [mul_comm (1+(n:ℝ)*N) (eval n k alive N 1)])

theorem time_diverges {n k : ℕ} (hk : k<n) :
    Tendsto (fun N => time n k N 1) atTop atTop := by
  have hn : 0<n := by omega
  have step (j : ℕ) : (1/(n:ℝ))*(1/((j:ℝ)+1)) ≤ eval n k alive j 1 := by
    apply le_trans _ (survival_lower hk j)
    rw [one_div_mul_one_div]
    apply one_div_le_one_div_of_le (by positivity)
    have h : (1:ℝ)≤n := by exact_mod_cast hn
    linarith
  have hlim := Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop
    (by positivity : 0 < 1/(n:ℝ))
  apply tendsto_atTop_mono (f:=fun N => (1/(n:ℝ))*(∑ j ∈ range N, 1/((j:ℝ)+1))) _ hlim
  intro N
  rw [time_eq_survival_sum hn,mul_sum]
  exact sum_le_sum fun j _ => step j

private theorem time_absorbed {n : ℕ} (hn : 0<n) (k N : ℕ) : time n k N 0 = 0 := by
  induction N with
  | zero => rfl
  | succ N ih => simp [time_step hn,alive,move,ih,uniform]

theorem all_win_one_roll {n : ℕ} (hn : 0<n) (N : ℕ) :
    time n n (N+1) 1 = 1 ∧ dollars n n (N+1) 1 = ((n:ℝ)+1)/2 := by
  have ht : time n n (N+1) 1 = 1 := by
    rw [time_step hn,show alive 1=1 by simp [alive],add_eq_left]
    unfold uniform
    have hh (i : ℕ) (hi : i∈range n) : time n n N (move n 1 (i+1))=0 := by
      simpa [move,children,show i+1≤n by simpa using hi] using time_absorbed hn n N
    simp [sum_eq_zero hh]
  refine ⟨ht,?_⟩
  rw [dollars_identity hn (le_refl _),ht,mul_one,drift]
  have h : (n:ℝ)≠0 := by positivity
  field_simp
  ring

theorem dollars_diverge_pos {n k : ℕ} (hk : k<n) (hd : 0<drift n k) :
    Tendsto (fun N => dollars n k N 1) atTop atTop := by
  simpa only [dollars_identity (by omega : 0<n) hk.le] using (time_diverges hk).const_mul_atTop hd

theorem dollars_diverge_neg {n k : ℕ} (hk : k<n) (hd : drift n k<0) :
    Tendsto (fun N => dollars n k N 1) atTop atBot := by
  have h := tendsto_neg_atTop_atBot.comp ((time_diverges hk).const_mul_atTop (neg_pos.mpr hd))
  simpa only [dollars_identity (by omega : 0<n) hk.le,Function.comp_def,neg_mul,neg_neg] using h

/-- A finite sequence of independent fair faces, using zero-based indices internally. -/


def wordMean {n N : ℕ} (f : Word n N → ℝ) : ℝ := (∑ w, f w)/(n:ℝ)^N



private theorem word_split {n N : ℕ} (f : Word n (N+1) → ℝ) :
    wordMean f = (∑ x : Fin n, wordMean (fun v : Word n N => f (Fin.cons x v)))/(n:ℝ) := by
  let e := Fin.consEquiv (fun _ : Fin (N+1) => Fin n)
  unfold wordMean
  rw [← e.sum_comp f,Fintype.sum_prod_type,pow_succ,←sum_div,div_div]
  rfl

private theorem word_add_constant {n N : ℕ} (hn : 0<n) (c : ℝ) (f : Word n N → ℝ) :
    wordMean (fun w => c+f w) = c+wordMean f := by
  have h : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [wordMean,sum_add_distrib,add_div,h,Word]

theorem word_reward {n : ℕ} (hn : 0<n) (k : ℕ) (pay : ℕ → ℝ) (N s : ℕ) :
    wordMean (pathPay (n:=n) k pay N s) = reward n k pay N s := by
  induction N generalizing s with
  | zero => simp [wordMean,pathPay,reward]
  | succ N ih =>
    rw [word_split]
    simp only [pathPay,Fin.cons_zero,Fin.tail_cons,word_add_constant hn,ih,reward,uniform]
    rw [← Fin.sum_univ_eq_sum_range]

theorem finite_word_identity {n k : ℕ} (hn : 0<n) (hk : k≤n) (N s : ℕ) :
    wordMean (pathPay (n:=n) k (gain k) N s) =
      drift n k * wordMean (pathPay (n:=n) k (fun _ => 1) N s) := by
  rw [word_reward hn,word_reward hn]
  exact dollars_identity hn hk N s

end
end DieStopped

namespace DieExtinction
open Finset Filter
open scoped Topology
noncomputable section

/-- A die face x ≤ k replaces the pending roll by zero rolls, and a higher x by x rolls. -/
def offspring (k x : ℕ) := if x ≤ k then 0 else x

/-- A single ancestor has generation-g population generating function given by composition.
Every high face supplies independent copies of the previous generation. -/




theorem pgf_dice {n k : ℕ} (hk : k ≤ n) (s : ℝ) :
    pgf n k s = (∑ x ∈ Ioc 0 n,s^(offspring k x))/(n:ℝ) := by
  have h : Ioc (0:ℕ) n = Ioc 0 k ∪ Ioc k n := by ext i; simp; omega
  have hd : Disjoint (Ioc (0:ℕ) k) (Ioc k n) := disjoint_left.mpr (by intro i hi hj; simp_all; omega)
  rw [h,sum_union hd]
  have hl : ∑ x ∈ Ioc 0 k,s^(offspring k x) = (k:ℝ) := by
    calc _ = ∑ _x ∈ Ioc 0 k,(1:ℝ) := sum_congr rfl fun x hx => by simp [offspring,(mem_Ioc.mp hx).2]
         _ = _ := by simp
  have hh : ∑ x ∈ Ioc k n,s^(offspring k x) = ∑ x ∈ Ioc k n,s^x :=
    sum_congr rfl fun x hx => by simp [offspring,(mem_Ioc.mp hx).1.not_ge]
  rw [hl,hh,pgf]

private theorem pgf_nonneg (n k : ℕ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ pgf n k s := by
  unfold pgf; positivity
private theorem pgf_mono (n k : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : pgf n k s ≤ pgf n k t := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact add_le_add_right (sum_le_sum fun _ _ => pow_le_pow_left₀ hs hst _) _
theorem pgf_one {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) : pgf n k 1 = 1 := by
  simp [pgf,Nat.cast_sub hk,div_eq_one_iff_eq (by positivity : (n:ℝ)≠0)]

theorem depth_succ (n k g : ℕ) : byDepth n k (g+1) = pgf n k (byDepth n k g) :=
  Function.iterate_succ_apply' _ _ _
private theorem bound_depth {n k : ℕ} {s : ℝ} (hs : 0 ≤ s) (hf : pgf n k s ≤ s) :
    ∀ g, 0 ≤ byDepth n k g ∧ byDepth n k g ≤ s := by
  intro g
  induction g with
  | zero => exact ⟨le_rfl,hs⟩
  | succ g ih => rw [depth_succ]; exact ⟨pgf_nonneg _ _ ih.1,(pgf_mono _ _ ih.1 ih.2).trans hf⟩

theorem least_prefixed {n k : ℕ} {s : ℝ} (hs : 0 ≤ s) (hf : pgf n k s ≤ s) : q n k ≤ s :=
  ciSup_le fun g => (bound_depth hs hf g).2

theorem limit_fixed {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    Tendsto (byDepth n k) atTop (𝓝 (q n k)) ∧ 0 ≤ q n k ∧ q n k ≤ 1 ∧ pgf n k (q n k)=q n k := by
  have H := bound_depth (by norm_num : (0:ℝ) ≤ 1) (pgf_one hn hk).le
  have hb : BddAbove (Set.range (byDepth n k)) := ⟨1,by rintro _ ⟨g,rfl⟩; exact (H g).2⟩
  have hm : Monotone (byDepth n k) := by
    apply monotone_nat_of_le_succ
    intro g
    induction g with
    | zero => exact (H 1).1
    | succ g ih => simpa only [←depth_succ] using pgf_mono n k (H g).1 ih
  have ht : Tendsto (byDepth n k) atTop (𝓝 (q n k)) := tendsto_atTop_ciSup hm hb
  refine ⟨ht,(H 0).1.trans (le_ciSup hb 0),least_prefixed zero_le_one (pgf_one hn hk).le,?_⟩
  have hc : Continuous (pgf n k) := by unfold pgf; fun_prop
  apply tendsto_nhds_unique (hc.continuousAt.tendsto.comp ht)
  exact ((tendsto_add_atTop_iff_nat 1).mpr ht).congr (fun g => depth_succ n k g)

private theorem pgf_critical {n : ℕ} (hn : 0 < n) (s : ℝ) :
    pgf n (n-1) s = (((n:ℝ)-1)+s^n)/n := by
  have he : Ioc (n-1) n={n} := by ext x; simp; omega
  simp [pgf,he,Nat.cast_sub (show 1 ≤ n by omega)]

private theorem bernoulli_strict {s : ℝ} (hs : 0 ≤ s) (h1 : s < 1) :
    ∀ n : ℕ, 2 ≤ n → 1+n*(s-1) < s^n := by
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => norm_num; nlinarith [sq_pos_of_pos (sub_pos.mpr h1)]
  | succ n hn ih => 
    have hp : s^n ≤ 1 := pow_le_one₀ hs h1.le
    rw [pow_succ,Nat.cast_succ]
    nlinarith only [ih,mul_nonneg (sub_nonneg.mpr h1.le) (sub_nonneg.mpr hp)]

theorem critical_extinction {n : ℕ} (hn : 2 ≤ n) : q n (n-1)=1 := by
  obtain ⟨_,h0,h1,hf⟩ := limit_fixed (n:=n) (k:=n-1) (by omega) (Nat.sub_le ..)
  apply h1.antisymm
  by_contra! hh
  have hb := bernoulli_strict h0 hh n hn
  rw [pgf_critical (by omega)] at hf
  have hn' : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  rw [div_eq_iff hn'] at hf
  linarith

private theorem half_power {m : ℕ} (hm : 0 < m) :
    ((m:ℝ)/(m+1))^m ≤ 1/2 := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have he := one_add_mul_le_pow (by linarith [one_div_pos.mpr hm'] : (-2:ℝ) ≤ 1/(m:ℝ)) m
  have hval : 1+(m:ℝ)*(1/m)=2 := by field_simp; norm_num
  rw [hval] at he
  have hrep : (m:ℝ)/(m+1)=1/(1+1/m) := by field_simp
  rw [hrep,div_pow,one_pow]
  exact one_div_le_one_div_of_le (by norm_num) he

/-- In the surviving regime there is at least a 1/n probability of never emptying. -/
theorem supercritical_bound {n k : ℕ} (hk : k+2 ≤ n) : q n k ≤ ((n:ℝ)-1)/n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  let s : ℝ := m/(m+1)
  have hm : 0 < m := by omega
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have h1 : s ≤ 1 := by dsimp [s]; apply (div_le_one (by positivity)).mpr; linarith
  have hs1 : s^m ≤ 1/2 := half_power hm
  have hs2 : s^(m+1) ≤ 1/2 := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (pow_nonneg hs _) h1).trans hs1
  have he : Ioc k (m+1) = insert (m+1) (insert m (Ioc k (m-1))) := by ext x; simp; omega
  have hnot1 : m+1 ∉ insert m (Ioc k (m-1)) := by simp
  have hnot2 : m ∉ Ioc k (m-1) := by simp; omega
  have hsum : (∑ x ∈ Ioc k (m-1), s^x) ≤ ((m-1-k:ℕ):ℝ) := by
    calc _ ≤ ∑ _x ∈ Ioc k (m-1),(1:ℝ) := sum_le_sum fun x _ => pow_le_one₀ hs h1
         _ = _ := by simp
  have hpre : pgf (m+1) k s ≤ s := by
    rw [pgf,he,sum_insert hnot1,sum_insert hnot2,Nat.cast_succ,div_le_iff₀ (by positivity)]
    dsimp only [s]
    have hr : (m:ℝ)/(m+1)*(m+1)=m := by field_simp
    rw [hr]
    have hcast : ((m-1-k:ℕ):ℝ) = (m:ℝ)-1-k := by
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
    rw [hcast] at hsum
    linarith
  simpa only [Nat.cast_succ,add_sub_cancel_right] using least_prefixed hs hpre

theorem q_eq_one_iff {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : q n k=1 ↔ n-1 ≤ k := by
  have hn : 0 < n := by omega
  constructor
  · intro h
    by_contra! hh
    have hu := supercritical_bound (n:=n) (k:=k) (by omega)
    rw [h] at hu
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    rw [le_div_iff₀ hn'] at hu
    linarith
  · intro h
    by_cases he : k=n
    · subst k
      have hf := (limit_fixed (k:=n) hn le_rfl).2.2.2
      simpa [pgf,div_self (by exact_mod_cast hn.ne' : (n:ℝ)≠0)] using hf.symm
    · have : k=n-1 := by omega
      subst k
      exact critical_extinction (by omega)

/-- The derivative at 1 is the expected population of that finite generation. -/
def meanOffspring (n k : ℕ) := (∑ x ∈ Ioc k n,(x:ℝ))/n

private theorem pgf_derivative (n k : ℕ) : HasDerivAt (pgf n k) (meanOffspring n k) 1 := by
  have hp (x : ℕ) : HasDerivAt (fun t : ℝ => t^x) (x:ℝ) 1 := by simpa using hasDerivAt_pow x (1:ℝ)
  have hs := HasDerivAt.fun_sum (u:=Ioc k n) (fun x _ => hp x)
  unfold pgf meanOffspring
  simpa only [zero_add,Pi.add_apply] using! ((hasDerivAt_const (1:ℝ) (k:ℝ)).add hs).div_const (n:ℝ)

theorem generation_mean {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) (g : ℕ) :
    deriv (generation n k g) 1 = (meanOffspring n k)^g :=
  (HasDerivAt.iterate (1:ℝ) (pgf_derivative n k) (pgf_one hn hk) g).deriv

abbrev Face (n : ℕ) := {x : ℕ // x ∈ Ioc 0 n}

def children {z n : ℕ} (k : ℕ) (w : Fin z → Face n) := ∑ i, offspring k (w i).val

/-- Roll one independent die for each of z parents and average the outcome after reproduction. -/
def oneGeneration (n k : ℕ) (f : ℕ → ℝ) (z : ℕ) :=
  (∑ w : Fin z → Face n, f (children k w))/(n:ℝ)^z

def population (n k : ℕ) (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0,z => f z
  | g+1,z => oneGeneration n k (population n k f g) z

theorem roll_pgf {n k : ℕ} (hk : k≤n) (s : ℝ) (z : ℕ) :
    oneGeneration n k (fun y => s^y) z = (pgf n k s)^z := by
  rw [pgf_dice hk,div_pow,oneGeneration]
  congr 1
  have h (w : Fin z → Face n) : s^children k w=∏ i,s^(offspring k (w i).val) :=
    (prod_pow_eq_pow_sum univ _ _).symm
  simp only [h,←Fintype.prod_sum (fun (_ : Fin z) (x : Face n) => s^(offspring k x.val)),
    prod_const,card_univ,Fintype.card_fin]
  congr 1
  simpa only [attach_eq_univ] using sum_attach (Ioc 0 n) (fun x : ℕ => s^(offspring k x))

theorem population_pgf {n k : ℕ} (hk : k≤n) (g z : ℕ) (s : ℝ) :
    population n k (fun j => s^j) g z = (generation n k g s)^z := by
  induction g generalizing z with
  | zero => rfl
  | succ g ih =>
    rw [population,funext ih,roll_pgf hk]
    simp only [generation,Function.iterate_succ_apply']

/-- Extinction by generation g is the probability of population zero for the independent-roll law. -/
theorem byDepth_probability {n k : ℕ} (hk : k≤n) (g : ℕ) :
    population n k (fun j => if j=0 then 1 else 0) g 1 = byDepth n k g := by
  have hz (j : ℕ) : (if j=0 then (1:ℝ) else 0)=0^j := by cases j <;> simp
  simpa only [hz,pow_one,byDepth] using population_pgf hk g 1 (0:ℝ)

theorem roll_mean {n k : ℕ} (hn : 0<n) (hk : k≤n) (z : ℕ) :
    oneGeneration n k Nat.cast z = (z:ℝ)*meanOffspring n k := by
  have hw (w : Fin z → Face n) : HasDerivAt (fun t : ℝ => t^(children k w)) (children k w:ℝ) 1 := by
    simpa using hasDerivAt_pow (children k w) (1:ℝ)
  have H := (HasDerivAt.fun_sum (u:=univ) (fun w _ => hw w)).div_const ((n:ℝ)^z)
  change HasDerivAt (fun t : ℝ => oneGeneration n k (fun j => t^j) z) (oneGeneration n k Nat.cast z) 1 at H
  rw [show (fun t : ℝ => oneGeneration n k (fun j => t^j) z) = (fun t => (pgf n k t)^z) from funext (fun t => roll_pgf hk t z)] at H
  have H' := (pgf_derivative n k).pow z
  rw [pgf_one hn hk,one_pow,mul_one] at H'
  exact H.unique H'

theorem population_mean {n k : ℕ} (hn : 0<n) (hk : k≤n) (g z : ℕ) :
    population n k Nat.cast g z = (z:ℝ)*(meanOffspring n k)^g := by
  induction g generalizing z with
  | zero => simp [population]
  | succ g ih =>
    rw [population,funext ih]
    have he (b : ℝ) : oneGeneration n k (fun i => (i:ℝ)*b) z = oneGeneration n k Nat.cast z*b := by
      unfold oneGeneration
      rw [←sum_mul]; ring
    rw [he,roll_mean hn hk,pow_succ]
    ring

/-- Expected total rolls for the first m generations, with the initial roll in generation zero. -/
def truncatedRolls (n k m : ℕ) := ∑ g ∈ range m,population n k Nat.cast g 1

theorem critical_truncation {n : ℕ} (hn : 0 < n) (m : ℕ) : truncatedRolls n (n-1) m = m := by
  have he : Ioc (n-1) n={n} := by ext x; simp; omega
  have h1 : meanOffspring n (n-1)=1 := by
    simp [meanOffspring,he,div_self (by exact_mod_cast hn.ne' : (n:ℝ)≠0)]
  simp [truncatedRolls,population_mean hn (Nat.sub_le ..),h1]

theorem critical_expected_infinite {n : ℕ} (hn : 2 ≤ n) :
    q n (n-1)=1 ∧ Tendsto (truncatedRolls n (n-1)) atTop atTop := by
  refine ⟨critical_extinction hn,?_⟩
  simpa only [show truncatedRolls n (n-1) = (fun m : ℕ => (m:ℝ)) from funext (critical_truncation (by omega))]
    using tendsto_natCast_atTop_atTop (R:=ℝ)

end
end DieExtinction

namespace DieStream
open Filter MeasureTheory ProbabilityTheory DieStopped
open scoped Topology ENNReal
noncomputable section





theorem atom_prob {n : ℕ} (hn : 0<n) : IsProbabilityMeasure (atom n) := by
  constructor
  simp [atom]; exact ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (by simp)

theorem prob {n : ℕ} (hn : 0<n) : IsProbabilityMeasure (law n) := by
  let := atom_prob hn
  unfold law
  infer_instance

theorem iid {n : ℕ} (hn : 0<n) : iIndepFun (fun j (ω : ℕ→Fin n) => ω j) (law n) := by
  let := atom_prob hn
  exact iIndepFun_infinitePi (X:=fun _ (x : Fin n) => x) (fun _ => measurable_id)

theorem coordinate {n : ℕ} (hn : 0<n) (j : ℕ) :
    MeasurePreserving (fun ω : ℕ → Fin n => ω j) (law n) (atom n) := by
  let := atom_prob hn
  exact measurePreserving_eval_infinitePi (fun _ : ℕ => atom n) j



private def asFin (N : ℕ) : ↥(Finset.range N) ≃ Fin N where
  toFun i := ⟨i.1,Finset.mem_range.mp i.2⟩
  invFun i := ⟨i.1,Finset.mem_range.mpr i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem prefix_law {n : ℕ} (hn : 0<n) (N : ℕ) : MeasurePreserving (initialWord N)
    (law n) (Measure.pi fun _ : Fin N => atom n) := by
  let := atom_prob hn
  have h₁ : MeasurePreserving (Finset.range N).restrict (law n)
      (Measure.pi fun _ : ↥(Finset.range N) => atom n) :=
    ⟨Finset.measurable_restrict _,Measure.infinitePi_map_restrict _⟩
  have h₂ := measurePreserving_piCongrLeft (fun _ : Fin N => atom n) (asFin N)
  convert h₂.comp h₁ using 1
  ext ω i
  rw [Function.comp_apply,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply]
  rfl

theorem atom_singleton {n : ℕ} (x : Fin n) : atom n {x}=(n:ℝ≥0∞)⁻¹ := by simp [atom]

theorem integral_prefix {n : ℕ} (hn : 0<n) (N : ℕ) (f : Word n N → ℝ) :
    (∫ ω, f (initialWord N ω) ∂law n) = wordMean f := by
  let := atom_prob hn
  have hp := prefix_law hn N
  have hf : Measurable f := .of_discrete
  rw [←integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable,hp.map_eq,integral_fintype Integrable.of_finite]
  simp only [Measure.real,Measure.pi_singleton,atom_singleton,ENNReal.toReal_pow,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,Finset.prod_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
    ←Finset.mul_sum,wordMean,div_eq_inv_mul,inv_pow]

theorem integrable_prefix {n : ℕ} (hn : 0<n) (N : ℕ) (f : Word n N → ℝ) :
    Integrable (fun ω => f (initialWord N ω)) (law n) := by
  let := atom_prob hn
  exact (prefix_law hn N).integrable_comp_of_integrable (Integrable.of_finite (μ:=Measure.pi fun _ : Fin N => atom n) (f:=f))

/-- The realized cumulative reward through the first N rolls, stopped when the budget reaches zero. -/


theorem pay_integral {n : ℕ} (hn : 0<n) (k : ℕ) (w : ℕ → ℝ) (N s : ℕ) :
    (∫ ω, pay k w N s ω ∂law n) = reward n k w N s :=
  (integral_prefix hn N _).trans (word_reward hn k w N s)

/-- Cumulative number of rolls before removal of the last pending roll, possibly infinite. -/


theorem measurable_lifetime {n : ℕ} (k s : ℕ) : Measurable (lifetime (n:=n) k s) := by
  apply Measurable.iSup
  intro N
  apply ENNReal.measurable_ofReal.comp
  exact (Measurable.of_discrete (f:=pathPay (n:=n) k (fun _ => 1) N s)).comp (measurable_pi_lambda _ (fun i => measurable_pi_apply i.val))

private theorem nonneg_rolls {n : ℕ} (k N s : ℕ) (w : Word n N) :
    0≤pathPay k (fun _ => 1) N s w := by
  induction N generalizing s with
  | zero => rfl
  | succ N ih =>
    simp only [pathPay,mul_one]
    apply add_nonneg _ (ih _ _)
    unfold alive; split_ifs <;> norm_num

theorem infinite_lifetime_mean {n k : ℕ} (hk : k<n) : (∫⁻ ω, lifetime k 1 ω ∂law n)=⊤ := by
  have hn : 0<n := by omega
  have hu (N : ℕ) : ENNReal.ofReal (time n k N 1) ≤ ∫⁻ ω, lifetime k 1 ω ∂law n := by
    have hi : Integrable (pay k (fun _ => 1) N 1) (law n) := integrable_prefix hn N (pathPay k (fun _ => 1) N 1)
    rw [show time n k N 1 = ∫ ω, pay k (fun _ => 1) N 1 ω ∂law n from (pay_integral hn k (fun _ => 1) N 1).symm,
      ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun ω => nonneg_rolls k N 1 (initialWord N ω)))]
    exact lintegral_mono (fun ω => le_iSup (fun j => ENNReal.ofReal (pay k (fun _ => 1) j 1 ω)) N)
  apply top_unique
  exact le_of_tendsto (ENNReal.tendsto_ofReal_atTop.comp (time_diverges hk)) (Eventually.of_forall hu)


/-- Outstanding rolls after processing a fixed word in chronological order. -/





private theorem measurable_empty {n : ℕ} (k N s : ℕ) : MeasurableSet (emptyAt (n:=n) k N s) :=
  ((Measurable.of_discrete (f:=remaining (n:=n) k N s)).comp
    (measurable_pi_lambda _ (fun i => measurable_pi_apply i.val))) (measurableSet_singleton 0)

theorem measurable_terminates {n : ℕ} (k s : ℕ) : MeasurableSet (terminates (n:=n) k s) :=
  MeasurableSet.iUnion (fun N => measurable_empty k N s)

private theorem remaining_snoc {n : ℕ} (k N s : ℕ) (w : Word n N) (j : Fin n) :
    remaining k (N+1) s (Fin.snoc w j) = move k (remaining k N s w) (j.val+1) := by
  induction N generalizing s with
  | zero => simp [remaining,Fin.snoc_zero]
  | succ N ih =>
    obtain ⟨⟨b,w⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (N+1) => Fin n)).surjective w
    change remaining k (N+2) s (Fin.snoc (Fin.cons b w) j)=move k (remaining k (N+1) s (Fin.cons b w)) (j.val+1)
    rw [←Fin.cons_snoc_eq_snoc_cons]
    simp only [remaining,Fin.cons_zero,Fin.tail_cons]
    exact ih _ _

theorem empty_mono {n : ℕ} (k s : ℕ) : Monotone (fun N => emptyAt (n:=n) k N s) := by
  apply monotone_nat_of_le_succ
  intro N ω hω
  change remaining k (N+1) s (initialWord (N+1) ω)=0
  have he : initialWord (N+1) ω = Fin.snoc (initialWord N ω) (ω N) := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [initialWord]
  rw [he,remaining_snoc,show remaining k N s (initialWord N ω)=0 from hω]
  rfl

private theorem remaining_mean {n : ℕ} (_hn : 0<n) (k N s : ℕ) (f : ℕ → ℝ) :
    wordMean (fun w : Word n N => f (remaining k N s w)) = eval n k f N s := by
  induction N generalizing s with
  | zero => simp [wordMean,remaining,eval,Word]
  | succ N ih =>
    let E := Fin.consEquiv (fun _ : Fin (N+1) => Fin n)
    unfold wordMean
    rw [←E.sum_comp (fun w => f (remaining k (N+1) s w)),Fintype.sum_prod_type,pow_succ,←div_div,Finset.sum_div]
    rw [eval,uniform,←Fin.sum_univ_eq_sum_range]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change (∑ y, f (remaining k (N+1) s (Fin.cons i y)))/(n:ℝ)^N = _
    simp only [remaining,Fin.cons_zero,Fin.tail_cons]
    exact ih _

private def hit (n k N s : ℕ) := eval n k (fun x => if x=0 then 1 else 0) N s

theorem hit_real {n : ℕ} (hn : 0<n) (k N s : ℕ) :
    (law n).real (emptyAt k N s)=hit n k N s := by
  rw [←integral_indicator_one (μ:=law n) (measurable_empty k N s)]
  have hh := (integral_prefix hn N (fun w => if remaining k N s w=0 then (1:ℝ) else 0)).trans
    (remaining_mean hn k N s (fun x => if x=0 then 1 else 0))
  simpa only [Set.indicator_apply,Pi.one_apply,emptyAt,Set.mem_ofPred_eq,hit] using hh

private theorem uniform_const' {n : ℕ} (hn : 0<n) (c : ℝ) : uniform n (fun _ => c)=c := by
  simp [uniform,hn.ne']
private theorem umono {n : ℕ} {f g : ℕ → ℝ} (h : ∀ i, f i≤g i) : uniform n f≤uniform n g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun _ _ => h _)) (Nat.cast_nonneg _)
private theorem uniform_add' (n : ℕ) (f g : ℕ → ℝ) : uniform n (fun i => f i+g i)=uniform n f+uniform n g := by
  simp [uniform,Finset.sum_add_distrib,add_div]

private theorem offspring_pgf {n k : ℕ} (hk : k≤n) (x : ℝ) (s : ℕ) :
    uniform n (fun i => x^move k (s+1) i)=x^s*DieExtinction.pgf n k x := by
  have h (n : ℕ) : (∑ i ∈ Finset.range n,x^(children k (i+1))) =
      ∑ i ∈ Finset.Ioc 0 n,x^(DieExtinction.offspring k i) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,Finset.sum_Ioc_succ_top (Nat.zero_le n),ih]; rfl
  rw [DieExtinction.pgf_dice hk]
  simp only [uniform,move,pow_add,←Finset.mul_sum,h]
  ring

private theorem hit_zero {n : ℕ} (hn : 0<n) (k N : ℕ) : hit n k N 0=1 := by
  induction N with
  | zero => rfl
  | succ N ih => change uniform n (fun _ => hit n k N 0)=1; rw [ih,uniform_const' hn]

private theorem hit_upper {n k : ℕ} (hn : 0<n) (hk : k≤n) (N s : ℕ) :
    hit n k N s≤DieExtinction.q n k ^ s := by
  obtain ⟨_,hq,_,hfix⟩ := DieExtinction.limit_fixed hn hk
  induction N generalizing s with
  | zero =>
    change (if s=0 then (1:ℝ) else 0) ≤ _
    split_ifs with h <;> first | simp [h] | positivity
  | succ N ih =>
    cases s with
    | zero => simp [hit_zero hn]
    | succ s =>
      change uniform n (fun i => hit n k N (move k (s+1) i)) ≤ _
      exact (umono (fun i => ih _)).trans_eq ((offspring_pgf hk _ s).trans (by rw [hfix,pow_succ]))

private theorem discounted {n k : ℕ} (hn : 0<n) (hk : k≤n) {x : ℝ} (hx : 0≤x) (h1 : x≤1)
    (hxf : x<DieExtinction.pgf n k x) (N s : ℕ) :
    x^s ≤ hit n k N s + (x/DieExtinction.pgf n k x)^N := by
  let ρ := x/DieExtinction.pgf n k x
  have hf : 0<DieExtinction.pgf n k x := hx.trans_lt hxf
  have hρ : 0≤ρ := div_nonneg hx hf.le
  have hρ1 : ρ≤1 := (div_le_one hf).mpr hxf.le
  change _ ≤ _ + ρ^N
  induction N generalizing s with
  | zero =>
    change x^s ≤ (if s=0 then 1 else 0) + ρ^0
    split_ifs with hs
    · simp [hs]
    · simpa only [pow_zero,zero_add] using pow_le_one₀ (n:=s) hx h1
  | succ N ih =>
    cases s with
    | zero => simp [hit_zero hn,pow_nonneg hρ]
    | succ s =>
      change x^(s+1) ≤ uniform n (fun i => hit n k N (move k (s+1) i))+ρ^(N+1)
      have H := umono (n:=n) (fun i => ih (move k (s+1) i))
      rw [offspring_pgf hk,uniform_add',uniform_const' hn] at H
      have he : ρ*(x^s*DieExtinction.pgf n k x)=x^(s+1) := by dsimp [ρ]; rw [pow_succ]; field_simp
      rw [←he]
      have hpos : 0≤uniform n (fun i => hit n k N (move k (s+1) i)) := by
        rw [←uniform_const' hn 0]
        apply umono
        intro i
        rw [←hit_real hn]
        positivity
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_left H hρ
        _ ≤ _ := by rw [mul_add,pow_succ]; nlinarith [mul_nonneg (sub_nonneg.mpr hρ1) hpos]

/-- The chronological stopped stream and the branching model have the same eventual extinction probability. -/
theorem termination_probability {n k : ℕ} (hn : 0<n) (hk : k≤n) :
    (law n).real (terminates k 1)=DieExtinction.q n k := by
  let := prob hn
  let p := (law n).real (terminates k 1)
  have hp : 0≤p := ENNReal.toReal_nonneg
  have ht : Tendsto (fun N => hit n k N 1) atTop (𝓝 p) := by
    have H := tendsto_measure_iUnion_atTop (μ:=law n) (empty_mono k 1)
    have hr := (ENNReal.tendsto_toReal (by exact measure_ne_top (law n) _)).comp H
    simpa only [Function.comp_def,←measureReal_def,hit_real hn,p,terminates] using hr
  apply le_antisymm
  · apply le_of_tendsto ht
    exact Eventually.of_forall (fun N => by simpa using hit_upper hn hk N 1)
  · by_contra! H
    obtain ⟨x,hpx,hxq⟩ := exists_between H
    have hx := hp.trans hpx.le
    have hx1 := hxq.le.trans (DieExtinction.limit_fixed hn hk).2.2.1
    have hxf : x<DieExtinction.pgf n k x := by
      by_contra! h
      exact hxq.not_ge (DieExtinction.least_prefixed hx h)
    have hr := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hx (hx.trans_lt hxf).le) ((div_lt_one (hx.trans_lt hxf)).mpr hxf)
    have hx' : x≤p+0 := ge_of_tendsto (ht.add hr) (Eventually.of_forall (fun N => by simpa only [pow_one] using discounted hn hk hx hx1 hxf N 1))
    linarith


private theorem pay_snoc {n : ℕ} (k : ℕ) (f : ℕ → ℝ) (N s : ℕ) (w : Word n N) (j : Fin n) :
    pathPay k f (N+1) s (Fin.snoc w j) =
      pathPay k f N s w + alive (remaining k N s w)*f (j.val+1) := by
  induction N generalizing s with
  | zero => simp [pathPay,remaining,Fin.snoc_zero]
  | succ N ih =>
    obtain ⟨⟨b,w⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (N+1) => Fin n)).surjective w
    change pathPay k f (N+2) s (Fin.snoc (Fin.cons b w) j) = pathPay k f (N+1) s (Fin.cons b w) +
      alive (remaining k (N+1) s (Fin.cons b w))*f _
    rw [←Fin.cons_snoc_eq_snoc_cons]
    simp only [pathPay,remaining,Fin.cons_zero,Fin.tail_cons,add_assoc,add_right_inj]
    exact ih _ _

theorem pay_step {n : ℕ} (k : ℕ) (f : ℕ → ℝ) (N s : ℕ) (ω : ℕ→Fin n) :
    pay k f (N+1) s ω = pay k f N s ω + alive (remaining k N s (initialWord N ω))*f ((ω N).val+1) := by
  have he : initialWord (N+1) ω = Fin.snoc (initialWord N ω) (ω N) := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [initialWord]
  simp only [pay,he,pay_snoc]

theorem lifetime_finite_iff {n : ℕ} (k s : ℕ) (ω : ℕ→Fin n) :
    lifetime k s ω≠⊤ ↔ ω ∈ terminates k s := by
  classical
  let t := fun N => pay k (fun _ => 1) N s ω
  have hstep (N : ℕ) : t (N+1) = t N + if ω∈emptyAt k N s then 0 else 1 := by
    by_cases he : remaining k N s (initialWord N ω)=0 <;> simp [t,pay_step,emptyAt,alive,he]
  have h0 : t 0=0 := rfl
  constructor
  · intro h
    by_contra hω
    have hx (N : ℕ) : ω ∉ emptyAt k N s := fun hh => hω (Set.mem_iUnion.mpr ⟨N,hh⟩)
    have hN (N : ℕ) : t N=N := by
      induction N with
      | zero => simpa using h0
      | succ N ih => rw [hstep,if_neg (hx N),ih,Nat.cast_succ]
    apply h
    apply top_unique
    apply le_of_tendsto (ENNReal.tendsto_ofReal_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
    filter_upwards with N
    change ENNReal.ofReal (N:ℝ) ≤ _
    rw [←hN N]
    exact le_iSup (fun j => ENNReal.ofReal (t j)) N
  · intro hω
    obtain ⟨M,hM⟩ := Set.mem_iUnion.mp hω
    have hsmall (N : ℕ) : t N≤N := by
      induction N with
      | zero => simp [h0]
      | succ N ih => rw [hstep,Nat.cast_succ]; split_ifs <;> linarith
    have hlarge (N : ℕ) (hMN : M≤N) : t N=t M := by
      induction N,hMN using Nat.le_induction with
      | base => rfl
      | succ N hN ih => rw [hstep,if_pos (empty_mono k s hN hM),add_zero,ih]
    have hbound : lifetime k s ω≤ENNReal.ofReal (M:ℝ) := by
      apply iSup_le
      intro N
      apply ENNReal.ofReal_le_ofReal
      change t N≤_
      rcases le_total N M with hh|hh
      · exact (hsmall N).trans (by exact_mod_cast hh)
      · rw [hlarge N hh]; exact hsmall M
    exact (hbound.trans_lt ENNReal.ofReal_lt_top).ne



/-- Before the first empty state, every face contributes its ordinary unstopped payoff. -/
theorem pay_unstopped {n : ℕ} (k s : ℕ) (ω : ℕ → Fin n) (w : ℕ → ℝ) (N : ℕ)
    (h : ∀ j<N, ω∉emptyAt k j s) :
    pay k w N s ω = ∑ i : Fin N, w ((ω i).val+1) := by
  induction N with
  | zero => simp [pay,pathPay]
  | succ N ih =>
    have hr : remaining k N s (initialWord N ω) ≠ 0 := h N (by omega)
    rw [pay_step, ih (fun j hj => h j (by omega)),Fin.sum_univ_castSucc]
    simp [alive,hr]

/-- The index of the first hit on finite paths, with value zero on paths of infinite lifetime. -/


theorem measurable_firstHit {n : ℕ} (k s : ℕ) : Measurable (firstHit (n:=n) k s) :=
  Nat.measurable_floor.comp (ENNReal.measurable_toReal.comp (measurable_lifetime k s))

theorem firstHit_spec {n : ℕ} (k s : ℕ) (ω : ℕ→Fin n) (hω : ω∈terminates k s) :
    lifetime k s ω = (firstHit k s ω:ℝ≥0∞) ∧ ω∈emptyAt k (firstHit k s ω) s ∧
      ∀ j<firstHit k s ω, ω∉emptyAt k j s := by
  classical
  have he := Set.mem_iUnion.mp hω
  let M := Nat.find he
  have hM : ω∈emptyAt k M s := Nat.find_spec he
  have hmin (j : ℕ) (hj : j<M) : ω∉emptyAt k j s := Nat.find_min he hj
  have hsmall (N : ℕ) (hN : N≤M) : pay k (fun _ => 1) N s ω = N := by
    rw [pay_unstopped k s ω _ N (fun j hj => hmin j (by omega))]
    simp
  have hlarge (N : ℕ) (hN : M≤N) : pay k (fun _ => 1) N s ω = M := by
    induction N,hN using Nat.le_induction with
    | base => exact hsmall M le_rfl
    | succ N hN ih =>
      have hr : remaining k N s (initialWord N ω)=0 := empty_mono k s hN hM
      simp only [pay_step,ih,alive,hr,if_true,zero_mul,add_zero]
  have hl : lifetime k s ω = (M:ℝ≥0∞) := by
    apply le_antisymm
    · apply iSup_le
      intro N
      rcases le_total N M with h|h
      · rw [hsmall N h]; simpa using h
      · rw [hlarge N h]; simp
    · have hh := le_iSup (fun N => ENNReal.ofReal (pay k (fun _ => 1) N s ω)) M
      simpa only [lifetime,hsmall M le_rfl,ENNReal.ofReal_natCast] using hh
  have hT : firstHit k s ω=M := by simp [firstHit,hl]
  rw [hT]
  exact ⟨hl,hM,hmin⟩

theorem pay_firstHit {n : ℕ} (k s : ℕ) (ω : ℕ→Fin n) (hω : ω∈terminates k s) (w : ℕ→ℝ) :
    pay k w (firstHit k s ω) s ω = ∑ i : Fin (firstHit k s ω), w ((ω i).val+1) :=
  pay_unstopped k s ω w _ (firstHit_spec k s ω hω).2.2

end
end DieStream

namespace DieDriftLaw
open MeasureTheory Filter Finset
open scoped ENNReal Topology
noncomputable section

def mean {n : ℕ} (w : Fin n → ℝ) : ℝ := (∑ i, w i) / n

def tilt {n : ℕ} (w : Fin n → ℝ) (c t : ℝ) : ℝ :=
  mean fun i => Real.exp (t * (c - w i))



/-- Each finite word has probability n^(-N), including the empty word. -/
def UniformPrefixes {n : ℕ} (P : Measure (ℕ → Fin n)) : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Fin n) → ℝ),
    (∫ ω, f (fun i => ω i) ∂P) = (∑ v, f v) / (n:ℝ)^N

theorem small_tilt {n : ℕ} (hn : 0<n) (w : Fin n → ℝ) {c : ℝ}
    (hc : c < mean w) : ∃ t > 0, 0 < tilt w c t ∧ tilt w c t < 1 := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have hzero : tilt w c 0 = 1 := by simp [tilt,mean,hn']
  have he (i : Fin n) :
      HasDerivAt (fun t : ℝ => Real.exp (t * (c - w i))) (c - w i) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (c-w i)).exp
  have hder : HasDerivAt (tilt w c) (c-mean w) 0 := by
    apply ((HasDerivAt.fun_sum (u := univ) fun i _ => he i).div_const (n:ℝ)).congr_deriv
    simp only [mean,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp hder).2.eventually_lt_const
    (show c-mean w<0 by linarith)
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t := self_mem_nhdsWithin
  obtain ⟨t,ht,hs⟩ := (hp.and hs).exists
  have ht' : 0<t := ht
  simp only [slope_fun_def_field,hzero,sub_zero] at hs
  refine ⟨t, ht', div_pos (sum_pos (fun i _ => Real.exp_pos _) ⟨⟨0,hn⟩,mem_univ _⟩)
    (by positivity), ?_⟩
  have := (div_lt_iff₀ ht').mp hs
  linarith

theorem exp_moment {n : ℕ} {P : Measure (ℕ → Fin n)} (hP : UniformPrefixes P)
    (w : Fin n → ℝ) (c t : ℝ) (N : ℕ) :
    (∫ ω, Real.exp (t*((N:ℝ)*c - partialSum w N ω)) ∂P) = (tilt w c t)^N := by
  let f (v : Fin N → Fin n) : ℝ := ∏ i, Real.exp (t*(c-w (v i)))
  have hf (ω : ℕ → Fin n) : Real.exp (t*((N:ℝ)*c - partialSum w N ω)) =
      f (fun i => ω i) := by
    rw [show t*((N:ℝ)*c-partialSum w N ω)=∑ i : Fin N,t*(c-w (ω i)) by
      simp [partialSum, ←mul_sum, sum_sub_distrib]]
    exact Real.exp_sum _ _
  simp_rw [hf]
  rw [hP N f]
  have H := Fintype.prod_sum (fun (_ : Fin N) (e : Fin n) => Real.exp (t*(c-w e)))
  simpa [f,tilt,mean,div_pow] using congrArg (fun z : ℝ => z/(n:ℝ)^N) H.symm

/-- On a single event of probability one the same integrable random variable
bounds the shortfall of every partial sum below any slope strictly below the drift. -/
theorem drawdown {n : ℕ} (hn : 0<n) {P : Measure (ℕ → Fin n)} (hP : UniformPrefixes P)
    (w : Fin n → ℝ) {c : ℝ} (hc : c < mean w) :
    ∃ U : (ℕ → Fin n) → ℝ, Integrable U P ∧ (∀ ω, 0 ≤ U ω) ∧
      ∀ᵐ ω ∂P, ∀ N : ℕ, (N:ℝ)*c - U ω ≤ partialSum w N ω := by
  obtain ⟨t,ht,hpos,hlt⟩ := small_tilt hn w hc
  let Z (N : ℕ) (ω : ℕ → Fin n) := Real.exp (t*((N:ℝ)*c-partialSum w N ω))
  have he (N : ℕ) : (∫ ω, Z N ω ∂P)=(tilt w c t)^N := exp_moment hP w c t N
  have hi N : Integrable (Z N) P := by
    by_contra h
    have hh := he N
    rw [integral_undef h] at hh
    exact (pow_ne_zero N hpos.ne') hh.symm
  let V (ω : ℕ → Fin n) : ℝ≥0∞ := ∑' N, ENNReal.ofReal (Z N ω)
  have hm N := (hi N).aemeasurable.ennreal_ofReal
  have hmV : AEMeasurable V P := AEMeasurable.tsum hm
  have hs : Summable (fun N => (tilt w c t)^N) :=
    summable_geometric_of_lt_one hpos.le hlt
  have hfinite : (∫⁻ ω, V ω ∂P) ≠ ⊤ := by
    dsimp only [V]
    rw [lintegral_tsum hm]
    have hi' N := ofReal_integral_eq_lintegral_ofReal (hi N) (ae_of_all _ (fun ω => (Real.exp_pos _).le))
    simp_rw [← hi',he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun N => pow_nonneg hpos.le N) hs]
    exact ENNReal.ofReal_ne_top
  refine ⟨fun ω => (V ω).toReal/t, (integrable_toReal_of_lintegral_ne_top hmV hfinite).div_const _,
    fun ω => div_nonneg ENNReal.toReal_nonneg ht.le, ?_⟩
  filter_upwards [ae_lt_top' hmV hfinite] with ω hω
  intro N
  have hterm : ENNReal.ofReal (Z N ω) ≤ V ω := ENNReal.le_tsum N
  have hreal := ENNReal.toReal_mono hω.ne hterm
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hreal
  have hex := Real.add_one_le_exp (t*((N:ℝ)*c-partialSum w N ω))
  change Real.exp _ ≤ _ at hreal
  have hprod : ((N:ℝ)*c-partialSum w N ω)*t ≤ (V ω).toReal := by nlinarith
  have := (le_div_iff₀ ht).mpr hprod
  linarith


theorem measurable_partialSum {n : ℕ} (w : Fin n → ℝ) (N : ℕ) :
    Measurable (partialSum w N) :=
  univ.measurable_sum fun i _ => (measurable_of_countable w).comp (measurable_pi_apply i.val)

/-- The maximum downward deviation below the line of slope c. -/
def deficit {n : ℕ} (w : Fin n → ℝ) (c : ℝ) (ω : ℕ → Fin n) : ℝ≥0∞ :=
  ⨆ N : ℕ, ENNReal.ofReal ((N:ℝ)*c-partialSum w N ω)

theorem expected_deficit_finite {n : ℕ} (hn : 0<n) {P : Measure (ℕ → Fin n)}
    (hP : UniformPrefixes P) (w : Fin n → ℝ) {c : ℝ} (hc : c < mean w) :
    (∫⁻ ω, deficit w c ω ∂P) < ⊤ := by
  obtain ⟨U,hU,hU0,hb⟩ := drawdown hn hP w hc
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (U ω) ∂P := by
      apply lintegral_mono_ae
      filter_upwards [hb] with ω hω
      exact iSup_le fun N => ENNReal.ofReal_le_ofReal (by linarith [hω N])
    _ < ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hU (ae_of_all _ hU0)]
      exact ENNReal.ofReal_lt_top

theorem measurable_random_sum {n : ℕ} (w : Fin n → ℝ) {T : (ℕ → Fin n) → ℕ}
    (hT : Measurable T) : Measurable (fun ω => partialSum w (T ω) ω) := by
  have h : Measurable (fun p : (ℕ → Fin n) × ℕ => partialSum w p.2 p.1) :=
    measurable_from_prod_countable_left (measurable_partialSum w)
  exact h.comp (measurable_id.prodMk hT)

/-- A finite-valued index of infinite mean has a well-defined, positive infinite
expected payoff whenever the increment mean is positive. No stopping-time property is needed. -/
theorem terminal_positive {n : ℕ} (hn : 0<n) {P : Measure (ℕ → Fin n)}
    (hP : UniformPrefixes P) (w : Fin n → ℝ) (hd : 0 < mean w)
    {T : (ℕ → Fin n) → ℕ} (hT : Measurable T)
    (hinfty : ¬ Integrable (fun ω => (T ω : ℝ)) P) :
    (∫⁻ ω, ENNReal.ofReal (-partialSum w (T ω) ω) ∂P) < ⊤ ∧
      (∫⁻ ω, ENNReal.ofReal (partialSum w (T ω) ω) ∂P) = ⊤ := by
  let c := mean w/2
  have hc : 0<c := half_pos hd
  obtain ⟨U,hU,hU0,hb⟩ := drawdown hn hP w (show c < mean w by exact half_lt_self hd)
  let X (ω : ℕ → Fin n) := partialSum w (T ω) ω
  have hX : Measurable X := measurable_random_sum w hT
  have hneg : (∫⁻ ω, ENNReal.ofReal (-X ω) ∂P) < ⊤ := by
    calc
      _ ≤ ∫⁻ ω, ENNReal.ofReal (U ω) ∂P := by
        apply lintegral_mono_ae
        filter_upwards [hb] with ω hω
        apply ENNReal.ofReal_le_ofReal
        have h0 : 0 ≤ (T ω : ℝ)*c := mul_nonneg (Nat.cast_nonneg _) hc.le
        dsimp [X]; linarith [hω (T ω)]
      _ < ⊤ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hU (ae_of_all _ hU0)]
        exact ENNReal.ofReal_lt_top
  refine ⟨hneg,?_⟩
  by_contra hfin
  have hplus : Integrable (fun ω => max (X ω) 0) P := by
    apply (lintegral_ofReal_ne_top_iff_integrable (hX.max measurable_const).aestronglyMeasurable
      (ae_of_all _ fun _ => le_max_right _ _)).mp
    change (∫⁻ ω, ENNReal.ofReal (max (X ω) (0:ℝ)) ∂P) ≠ ⊤
    simpa [X] using hfin
  apply hinfty
  apply ((hplus.add hU).div_const c).mono' ((measurable_of_countable (fun i : ℕ => (i:ℝ))).comp hT).aestronglyMeasurable
  filter_upwards [hb] with ω hω
  change ‖(T ω : ℝ)‖ ≤ (max (X ω) 0 + U ω)/c
  rw [Real.norm_natCast]
  apply (le_div_iff₀ hc).mpr
  have h1 := hω (T ω)
  have h2 := le_max_left (X ω) 0
  change _ ≤ max (X ω) 0 + U ω
  dsimp [X] at h2
  linarith

theorem terminal_negative {n : ℕ} (hn : 0<n) {P : Measure (ℕ → Fin n)}
    (hP : UniformPrefixes P) (w : Fin n → ℝ) (hd : mean w < 0)
    {T : (ℕ → Fin n) → ℕ} (hT : Measurable T)
    (hinfty : ¬ Integrable (fun ω => (T ω : ℝ)) P) :
    (∫⁻ ω, ENNReal.ofReal (partialSum w (T ω) ω) ∂P) < ⊤ ∧
      (∫⁻ ω, ENNReal.ofReal (-partialSum w (T ω) ω) ∂P) = ⊤ := by
  have hav : mean (fun i => -w i) = -mean w := by simp [mean, neg_div]
  have h := terminal_positive hn hP (fun i => -w i) (by rw [hav]; linarith) hT hinfty
  simpa [partialSum] using h

/-- On every infinite run outside a null set, partial rewards tend to positive infinity. -/
theorem positive_walk_limit {n : ℕ} (hn : 0<n) {P : Measure (ℕ → Fin n)}
    (hP : UniformPrefixes P) (w : Fin n → ℝ) (hd : 0 < mean w) :
    ∀ᵐ ω ∂P, Tendsto (fun N => partialSum w N ω) atTop atTop := by
  obtain ⟨U,_,_,hb⟩ := drawdown hn hP w (half_lt_self hd)
  filter_upwards [hb] with ω hω
  refine tendsto_atTop_mono hω ?_
  simpa only [sub_eq_add_neg] using
    tendsto_atTop_add_const_right atTop (-U ω)
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const (half_pos hd))

open Classical in
/-- On infinite runs give the observable its specified extended value. -/


theorem terminal_extended {n : ℕ} (hn : 0<n) {P : Measure (ℕ → Fin n)}
    (hP : UniformPrefixes P) (w : Fin n → ℝ) (hd : 0 < mean w)
    (s : Set (ℕ → Fin n)) (hs : MeasurableSet s) {T : (ℕ → Fin n) → ℕ}
    (hT : Measurable T)
    (hlife : (∫⁻ ω, onInfinite s ⊤ (fun ω => (T ω:ℝ≥0∞)) ω ∂P) = ⊤) :
    (∫⁻ ω, onInfinite s 0 (fun ω => ENNReal.ofReal (-partialSum w (T ω) ω)) ω ∂P) < ⊤ ∧
    (∫⁻ ω, onInfinite s ⊤ (fun ω => ENNReal.ofReal (partialSum w (T ω) ω)) ω ∂P) = ⊤ := by
  classical
  obtain ⟨U,hU,hU0,hb⟩ := drawdown hn hP w (half_lt_self hd)
  constructor
  · calc
      _ ≤ ∫⁻ ω, ENNReal.ofReal (U ω) ∂P := by
        apply lintegral_mono_ae
        filter_upwards [hb] with ω hω
        by_cases h : ω ∈ s
        · simp [onInfinite,h]
        simp only [onInfinite,if_neg h]
        apply ENNReal.ofReal_le_ofReal
        have hnn : 0 ≤ (T ω:ℝ)*(mean w/2) := by positivity
        linarith [hω (T ω)]
      _ < ⊤ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hU (ae_of_all _ hU0)]
        exact ENNReal.ofReal_lt_top
  · by_cases h : P s = 0
    · have ha := measure_eq_zero_iff_ae_notMem.mp h
      have htime : (∫⁻ ω, (T ω : ℝ≥0∞) ∂P) = ⊤ := by
        rw [←hlife]
        apply lintegral_congr_ae
        filter_upwards [ha] with ω hω
        simp [onInfinite,hω]
      have hi : ¬Integrable (fun ω => (T ω:ℝ)) P := by
        intro hi
        have H := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω => Nat.cast_nonneg (T ω))
        simp only [ENNReal.ofReal_natCast,htime] at H
        exact ENNReal.ofReal_ne_top H
      rw [←(terminal_positive hn hP w hd hT hi).2]
      apply lintegral_congr_ae
      filter_upwards [ha] with ω hω
      simp [onInfinite,hω]
    · apply eq_top_iff.mpr
      calc
        ⊤ = ∫⁻ ω, s.indicator (fun _ => (⊤:ℝ≥0∞)) ω ∂P := by
          rw [lintegral_indicator_const hs, ENNReal.top_mul h]
        _ ≤ _ := by
          apply lintegral_mono
          intro ω
          by_cases hω : ω ∈ s <;> simp [onInfinite,hω]

end
end DieDriftLaw

namespace DieTrees
open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

inductive Tree
  | one
  | two
  | fork : Tree → Tree → Tree → Tree
  deriving DecidableEq, Countable

noncomputable section

def branch (p : Tree × Tree × Tree) := Tree.fork p.1 p.2.1 p.2.2
theorem branch_inj : Function.Injective branch := by
  rintro ⟨a,b,c⟩ ⟨x,y,z⟩ h
  simpa [branch] using h

def levels : ℕ → Finset Tree
  | 0 => ∅
  | n+1 => insert .one (insert .two (((levels n) ×ˢ ((levels n) ×ˢ (levels n))).image branch))

def depth : Tree → ℕ
  | .one | .two => 1
  | .fork a b c => max (depth a) (max (depth b) (depth c)) + 1

theorem mem_levels (t : Tree) (n : ℕ) : t ∈ levels n ↔ depth t ≤ n := by
  induction n generalizing t with
  | zero => cases t <;> simp [levels,depth]
  | succ n ih =>
    cases t with
    | one => simp [levels,depth]
    | two => simp [levels,depth]
    | fork a b c =>
      simp [levels,depth,branch,ih,Finset.mem_product]

theorem cofinal : Tendsto levels atTop atTop :=
  Monotone.tendsto_atTop_finset
    (fun _ _ h _ hx => (mem_levels _ _).2 (((mem_levels _ _).1 hx).trans h))
    (fun t => ⟨depth t, (mem_levels t _).2 le_rfl⟩)

def w : Tree → ℝ
  | .one | .two => 1/3
  | .fork a b c => w a * w b * w c / 3

theorem wpos (t : Tree) : 0 < w t := by
  induction t with
  | one | two => norm_num [w]
  | fork a b c ha hb hc => simp only [w]; positivity

theorem sum_levels {R : Type*} [AddCommMonoid R] (f : Tree → R) (n : ℕ) :
    ∑ t ∈ levels (n+1), f t =
      f .one + (f .two + ∑ a ∈ levels n, ∑ b ∈ levels n, ∑ c ∈ levels n, f (.fork a b c)) := by
  classical
  simp [levels,branch,Finset.sum_image (f:=f) (fun _ _ _ _ h => branch_inj h),
    Finset.sum_product]

def mass (n : ℕ) := ∑ t ∈ levels n, w t

theorem mass_succ (n : ℕ) : mass (n+1) = (2 + mass n ^ 3)/3 := by
  unfold mass
  rw [sum_levels]
  simp only [w,← Finset.sum_div,← Finset.mul_sum,← Finset.sum_mul]
  ring

theorem mass_le (n : ℕ) : mass n ≤ 1 := by
  induction n with
  | zero => simp [mass,levels]
  | succ n ih =>
    rw [mass_succ]
    have h : mass n ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ (sum_nonneg (fun t _ => (wpos t).le)) ih _
    linarith

theorem w_summable : Summable w := by
  apply summable_of_sum_le (c:=1) (fun t => (wpos t).le)
  intro S
  obtain ⟨n,hn⟩ := (cofinal.eventually (eventually_ge_atTop S)).exists
  exact (Finset.sum_le_sum_of_subset_of_nonneg hn (fun t _ _ => (wpos t).le)).trans (mass_le n)

theorem mass_one : HasSum w 1 := by
  let m := ∑' t, w t
  have hm : Tendsto mass atTop (𝓝 m) := w_summable.hasSum.comp cofinal
  have h0 : 0 ≤ m := tsum_nonneg (fun t => (wpos t).le)
  have h1 : m ≤ 1 := le_of_tendsto' hm mass_le
  have he : m = (2 + m^3)/3 := by
    apply tendsto_nhds_unique (hm.comp (tendsto_add_atTop_nat 1))
    simpa only [Function.comp_def,mass_succ] using
      (tendsto_const_nhds.add (hm.pow 3)).div_const 3
  have hf : (m-1)^2*(m+2) = 0 := by nlinarith
  have : m=1 := by
    rcases mul_eq_zero.mp hf with H|H
    · nlinarith
    · linarith
  exact this ▸ w_summable.hasSum

end
end DieTrees

namespace DieTreeLaw
open DieTrees Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

noncomputable section

instance treeSpace : MeasurableSpace Tree := ⊤
instance treeDiscrete : DiscreteMeasurableSpace Tree := ⟨fun _ => trivial⟩

def treePmf : PMF Tree := ⟨fun t => ENNReal.ofReal (w t), by
  simpa [ENNReal.ofReal] using ENNReal.hasSum_coe.2 (mass_one.toNNReal (fun t => (wpos t).le))⟩

def payoff : Tree → ℝ
  | .one => 1
  | .two => 2
  | .fork a b c => -3 + payoff a + payoff b + payoff c

def charge (t : Tree) : ℝ := 2*payoff t-3

def law : Measure ℝ := treePmf.toMeasure.map charge

instance law_prob : IsProbabilityMeasure law := Measure.isProbabilityMeasure_map
  (Measurable.of_discrete.aemeasurable (f:=charge))

def wave (t y : ℝ) : ℂ := Complex.exp (((t:ℂ)*(y:ℂ))*Complex.I)
def atom (t : ℝ) (x : Tree) := (w x:ℂ)*wave t (charge x)
def levelChar (t : ℝ) (n : ℕ) := ∑ x ∈ levels n, atom t x

theorem atom_norm (t : ℝ) (x : Tree) : ‖atom t x‖ = w x := by
  simp [atom,wave,Complex.norm_exp, abs_of_pos (wpos x)]

theorem char_limit (t : ℝ) : Tendsto (levelChar t) atTop (𝓝 (charFun law t)) := by
  have h : Summable (atom t) := Summable.of_norm (by simpa only [atom_norm] using w_summable)
  have hI : Integrable (fun x : Tree => wave t (charge x)) treePmf.toMeasure :=
    (integrable_const (1:ℝ)).mono (Measurable.of_discrete.aestronglyMeasurable)
      (ae_of_all _ fun x => by simp [wave,Complex.norm_exp])
  rw [charFun_apply_real]
  change Tendsto _ _ (𝓝 (∫ y, wave t y ∂(treePmf.toMeasure.map charge)))
  have hm : Continuous (wave t) := by unfold wave; fun_prop
  rw [integral_map (Measurable.of_discrete.aemeasurable (f:=charge)) hm.aestronglyMeasurable]
  rw [PMF.integral_eq_tsum _ _ hI]
  have hw (x : Tree) : (treePmf x).toReal = w x := ENNReal.toReal_ofReal (wpos x).le
  simp only [hw,Complex.real_smul]
  exact h.hasSum.comp cofinal

theorem atom_fork (t : ℝ) (a b c : Tree) :
    atom t (.fork a b c) = atom t a * atom t b * atom t c /3 := by
  have hc : charge (.fork a b c) = charge a+charge b+charge c := by
    simp [charge,payoff]; ring
  simp only [atom,w,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_mul,hc,
    Complex.ofReal_add,wave,mul_add,add_mul,Complex.exp_add]
  ring

theorem levelChar_succ (t : ℝ) (n : ℕ) :
    levelChar t (n+1) = ((2*Real.cos t:ℝ) + levelChar t n ^ 3)/3 := by
  have hb : atom t .one + atom t .two = (2*Real.cos t:ℝ)/3 := by
    have h1 : charge .one = -1 := by norm_num [charge,payoff]
    have h2 : charge .two = 1 := by norm_num [charge,payoff]
    simp [atom,w,h1,h2,wave,Complex.exp_mul_I,Complex.ofReal_cos]
    rw [←neg_mul,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]
    ring
  unfold levelChar
  rw [sum_levels,←add_assoc,hb]
  simp only [atom_fork,←Finset.sum_div,←Finset.mul_sum,←Finset.sum_mul]
  ring

theorem char_rec (t : ℝ) :
    3 * charFun law t = (2*Real.cos t:ℝ) + (charFun law t)^3 := by
  have h := char_limit t
  have h2 : Tendsto (fun n => levelChar t (n+1)) atTop (𝓝 (charFun law t)) :=
    h.comp (tendsto_add_atTop_nat 1)
  have H : charFun law t = ((2*Real.cos t:ℝ) + (charFun law t)^3)/3 := by
    apply tendsto_nhds_unique h2
    simpa only [levelChar_succ] using (tendsto_const_nhds.add (h.pow 3)).div_const 3
  linear_combination 3*H

theorem level_even (t : ℝ) (n : ℕ) : levelChar (-t) n = levelChar t n := by
  induction n with
  | zero => simp [levelChar,levels]
  | succ n ih => simp only [levelChar_succ,Real.cos_neg,ih]

theorem symm_law : law.map (fun x : ℝ => -x) = law := by
  apply Measure.ext_of_charFun
  funext t
  have hr : charFun (law.map (fun x : ℝ => -x)) t = charFun law (-t) := by
    simpa using charFun_map_mul (μ:=law) (-1) t
  rw [hr]
  exact tendsto_nhds_unique (char_limit (-t))
    ((char_limit t).congr (fun n => (level_even t n).symm))

end
end DieTreeLaw

namespace DieCritical
open MeasureTheory Filter
open scoped Topology ENNReal
noncomputable section

theorem charFun_re_cos (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    (charFun μ t).re = ∫ x, Real.cos (t*x) ∂μ := by
  let g (x : ℝ) := Complex.exp (((t:ℂ)*(x:ℂ))*Complex.I)
  have hg : Integrable g μ := (integrable_const (1:ℝ)).mono (by dsimp [g]; fun_prop)
    (ae_of_all _ fun x => by simp [g,Complex.norm_exp])
  rw [charFun_apply_real]
  change RCLike.re (∫ x, g x ∂μ) = _
  rw [←integral_re hg]
  simp [g,Complex.exp_re]

private theorem cusp {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f 0) (h0 : f 0=1)
    (hev : ∀ t, f (-t)=f t) (heq : ∀ t, 3*f t = 2*Real.cos t + (f t)^3) : False := by
  let d := deriv f 0
  have hd : HasDerivAt f d 0 := hf.hasDerivAt
  have hn : HasDerivAt f (-d) 0 := by
    have hk : HasDerivAt f d (-(0:ℝ)) := by simpa using hd
    simpa [Function.comp_def,hev] using hk.comp 0 (hasDerivAt_id (0:ℝ)).neg
  have hz : d=0 := by linarith [hd.unique hn]
  rw [hz] at hd
  have hd2 : HasDerivAt (fun t : ℝ => f (2*t)) 0 0 := by
    have hk : HasDerivAt f 0 (2*(0:ℝ)) := by simpa using hd
    simpa [Function.comp_def] using hk.comp 0 ((hasDerivAt_id (0:ℝ)).const_mul 2)
  have hq : Tendsto (fun t : ℝ => (f (2*t)-1)/t) (𝓝[≠] 0) (𝓝 0) := by
    apply hd2.tendsto_slope.congr
    intro t; simp [slope_def_field,h0]
  have hs : Tendsto (fun t : ℝ => Real.sin t/t) (𝓝[≠] 0) (𝓝 1) := by
    apply (show HasDerivAt Real.sin 1 0 by simpa using Real.hasDerivAt_sin 0).tendsto_slope.congr
    intro t; simp [slope_def_field]
  have hc : Tendsto (fun t : ℝ => f (2*t)+2) (𝓝[≠] 0) (𝓝 3) := by
    convert (hd2.continuousAt.add_const 2).tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ)) using 1
    norm_num [h0]
  have hl : Tendsto (fun t : ℝ => ((f (2*t)-1)/t)^2 * (f (2*t)+2)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (hq.pow 2).mul hc
  have hr : Tendsto (fun t : ℝ => 4*(Real.sin t/t)^2) (𝓝[≠] 0) (𝓝 4) := by
    simpa using (hs.pow 2).const_mul 4
  have hx : ∀ t : ℝ, ((f (2*t)-1)/t)^2 * (f (2*t)+2) = 4*(Real.sin t/t)^2 := by
    intro t
    have he := heq (2*t)
    rw [Real.cos_two_mul] at he
    by_cases ht : t=0
    · simp [ht]
    · field_simp
      nlinarith [Real.sin_sq_add_cos_sq t]
  have hbad : (0:ℝ)=4 := tendsto_nhds_unique (hl.congr hx) hr
  norm_num at hbad

theorem real_rec_of_complex {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsym : μ.map (fun x : ℝ => -x)=μ)
    (hrec : ∀ t : ℝ, 3*charFun μ t = 2*(Real.cos t:ℂ) + (charFun μ t)^3) (t : ℝ) :
    3*(charFun μ t).re = 2*Real.cos t + (charFun μ t).re^3 := by
  have hu := charFun_map_mul (μ:=μ) (-1) t
  simp only [neg_one_mul,hsym,charFun_neg] at hu
  obtain ⟨x,hx⟩ := Complex.conj_eq_iff_real.mp hu.symm
  have hh := hrec t
  rw [hx] at hh ⊢
  exact_mod_cast hh

theorem characteristic_on_interval {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hrec : ∀ t : ℝ, 3*(charFun μ t).re = 2*Real.cos t + (charFun μ t).re^3)
    {t : ℝ} (ht : t ∈ Set.Icc 0 Real.pi) :
    (charFun μ t).re = 2*Real.cos ((Real.pi+t)/3) := by
  set x := (charFun μ t).re
  set u := (Real.pi+t)/3
  set y := 2*Real.cos u
  have hx := abs_le.mp ((Complex.abs_re_le_norm (charFun μ t)).trans (norm_charFun_le_one _))
  change -1≤x ∧ x≤1 at hx
  have h₁ : Real.pi/3 ≤ u := by dsimp [u]; linarith [ht.1]
  have h₂ : u ≤ Real.pi-Real.pi/3 := by dsimp [u]; linarith [ht.2]
  have hu : u ∈ Set.Icc 0 Real.pi := ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  have hhi := Real.antitoneOn_cos (show Real.pi/3 ∈ Set.Icc 0 Real.pi by constructor <;> linarith [Real.pi_pos]) hu h₁
  have hlo := Real.antitoneOn_cos hu (show Real.pi-Real.pi/3 ∈ Set.Icc 0 Real.pi by constructor <;> linarith [Real.pi_pos]) h₂
  rw [Real.cos_pi_div_three] at hhi
  rw [Real.cos_pi_sub,Real.cos_pi_div_three] at hlo
  have hy : -1≤y ∧ y≤1 := ⟨by dsimp [y]; linarith,by dsimp [y]; linarith⟩
  have H := Real.cos_three_mul u
  rw [show 3*u=Real.pi+t by dsimp [u]; ring,add_comm Real.pi t,Real.cos_add_pi] at H
  have H' : (x-y)*(x^2+x*y+y^2-3)=0 := by
    dsimp [x,y]
    nlinarith [hrec t]
  rcases mul_eq_zero.mp H' with hz | hz
  · exact sub_eq_zero.mp hz
  · by_contra hxy
    have hX : x^2≤1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (show 0≤1+x by linarith [hx.1])]
    have hY : y^2≤1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hy.2) (show 0≤1+y by linarith [hy.1])]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)]

theorem not_integrable {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hrec : ∀ t : ℝ, 3*(charFun μ t).re = 2*Real.cos t + (charFun μ t).re^3) :
    ¬ Integrable id μ := by
  intro h
  have hm : MemLp id (1:ℕ) μ := by simpa using (memLp_one_iff_integrable).2 h
  apply cusp (f:=fun t => (charFun μ t).re) _ (by simp) (by intro t; simp) hrec
  exact Complex.differentiable_re.differentiableAt.comp 0
    ((contDiff_charFun hm).differentiable (by norm_num)).differentiableAt

theorem both_tails {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsym : μ.map (fun x : ℝ => -x)=μ)
    (hrec : ∀ t : ℝ, 3*(charFun μ t).re = 2*Real.cos t + (charFun μ t).re^3) :
    (∫⁻ x, ENNReal.ofReal x ∂μ)=⊤ ∧ (∫⁻ x, ENNReal.ofReal (-x) ∂μ)=⊤ := by
  have he : (∫⁻ x, ENNReal.ofReal x ∂μ) = ∫⁻ x, ENNReal.ofReal (-x) ∂μ := by
    calc
      _ = ∫⁻ x, ENNReal.ofReal x ∂(μ.map (fun x : ℝ => -x)) := by rw [hsym]
      _ = _ := lintegral_map (by fun_prop) (by fun_prop)
  suffices h : (∫⁻ x, ENNReal.ofReal x ∂μ)=⊤ from ⟨h,he ▸ h⟩
  by_contra ht
  apply not_integrable hrec
  refine ⟨measurable_id.aestronglyMeasurable,(hasFiniteIntegral_iff_norm _).2 ?_⟩
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal x + ENNReal.ofReal (-x) ∂μ := by
      apply lintegral_mono; intro x
      simp only [id_eq,Real.norm_eq_abs]
      rcases le_total 0 x with h|h <;> simp [abs_of_nonneg,abs_of_nonpos,h]
    _ = _ := lintegral_add_left (by fun_prop) _
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨(lt_top_iff_ne_top.mpr ht),he ▸ (lt_top_iff_ne_top.mpr ht)⟩

private theorem affine_tail {μ : Measure ℝ} [IsProbabilityMeasure μ] {f g : ℝ → ℝ}
    (hg : Measurable g) (hf : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) = ⊤)
    (hle : ∀ x, f x ≤ 2*g x+3) : (∫⁻ x, ENNReal.ofReal (g x) ∂μ)=⊤ := by
  by_contra ht
  have hv : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) < ⊤ := by
    calc
      _ ≤ ∫⁻ x, (2:ℝ≥0∞)*ENNReal.ofReal (g x)+3 ∂μ := by
        apply lintegral_mono; intro x
        apply (ENNReal.ofReal_le_ofReal (hle x)).trans
        simpa [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)] using ENNReal.ofReal_add_le (p:=2*g x) (q:=3)
      _ = 2*(∫⁻ x, ENNReal.ofReal (g x) ∂μ)+3 := by
        rw [lintegral_add_left (by fun_prop),lintegral_const_mul _ (by fun_prop)]
        simp
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num) (lt_top_iff_ne_top.mpr ht), by norm_num⟩
  simp [hf] at hv

theorem payoff_both_tails {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsym : μ.map (fun x : ℝ => -x)=μ)
    (hrec : ∀ t : ℝ, 3*(charFun μ t).re = 2*Real.cos t + (charFun μ t).re^3) :
    (∫⁻ x, ENNReal.ofReal ((x+3)/2) ∂μ)=⊤ ∧
    (∫⁻ x, ENNReal.ofReal (-((x+3)/2)) ∂μ)=⊤ := by
  obtain ⟨hp,hn⟩ := both_tails hsym hrec
  exact ⟨affine_tail (by fun_prop) hp (fun x => by linarith),
    affine_tail (by fun_prop) hn (fun x => by linarith)⟩

end
end DieCritical

namespace DieCritical
open MeasureTheory
open scoped Topology ENNReal
noncomputable section

private theorem cos_affine (a b : ℝ) (ha : a≠0) :
    (∫ t in 0..Real.pi, Real.cos (a*t+b)) =
    (Real.sin (a*Real.pi+b)-Real.sin b)/a := by
  have hd (t : ℝ) :
      HasDerivAt (fun s : ℝ => Real.sin (a*s+b)/a) (Real.cos (a*t+b)) t := by
    simpa [Function.comp_def,ha] using (((hasDerivAt_id t).const_mul a).add_const b).sin.div_const a
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=Real.pi)
    (fun t _ => hd t) (Continuous.intervalIntegrable (by fun_prop) _ _)
  simpa [sub_div] using H

private theorem cosine_coefficient (k : ℤ) :
    (∫ t in 0..Real.pi, 2*Real.cos ((Real.pi+t)/3)*Real.cos (k*t)) =
    if Even k then 0 else 6*Real.sqrt 3/(9*(k:ℝ)^2-1) := by
  have hminus : 1/3-(k:ℝ)≠0 := by
    intro h; have h' : (3:ℝ)*k=1 := by linarith
    have hh : (3:ℤ)*k=1 := by exact_mod_cast h'
    omega
  have hplus : 1/3+(k:ℝ)≠0 := by
    intro h; have h' : (3:ℝ)*k= -1 := by linarith
    have hh : (3:ℤ)*k= -1 := by exact_mod_cast h'
    omega
  have he (t : ℝ) : 2*Real.cos ((Real.pi+t)/3)*Real.cos (k*t) =
      Real.cos ((1/3-(k:ℝ))*t+Real.pi/3)+Real.cos ((1/3+(k:ℝ))*t+Real.pi/3) := by
    rw [Real.two_mul_cos_mul_cos]; congr 2 <;> ring
  simp_rw [he]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),cos_affine _ _ hminus,cos_affine _ _ hplus,
      show (1/3-(k:ℝ))*Real.pi+Real.pi/3= (Real.pi-Real.pi/3)-k*Real.pi by ring,
      show (1/3+(k:ℝ))*Real.pi+Real.pi/3= (Real.pi-Real.pi/3)+k*Real.pi by ring,
      Real.sin_sub_int_mul_pi,Real.sin_add_int_mul_pi,Real.sin_pi_sub,Real.sin_pi_div_three,
      neg_one_zpow_eq_ite]
  split_ifs with hp
  · ring
  · have hden : 9*(k:ℝ)^2-1≠0 := by
      intro hh
      have h := mul_ne_zero hminus hplus
      apply h; nlinarith
    field_simp
    ring_nf
    field_simp [show 1 - (k:ℝ)*3 ≠ 0 by intro h; apply hminus; linarith,
      show 1+(k:ℝ)*3 ≠ 0 by intro h; apply hplus; linarith,
      show -1+(k:ℝ)^2*9 ≠ 0 by intro h; apply hden; linarith]
    ring

theorem integer_atom {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsym : μ.map (fun x : ℝ => -x)=μ)
    (hrec : ∀ t : ℝ, 3*(charFun μ t).re = 2*Real.cos t + (charFun μ t).re^3)
    (hint : ∀ᵐ x ∂μ, ∃ j : ℤ, x=(j:ℝ)) (k : ℤ) :
    μ.real {(k:ℝ)} = if Even k then 0 else 6*Real.sqrt 3/(Real.pi*(9*(k:ℝ)^2-1)) := by
  have hh (t : ℝ) : (∫ x, Real.cos (t*(x-(k:ℝ))) ∂μ) = (charFun μ t).re*Real.cos (k*t) := by
    have hu := charFun_map_mul (μ:=μ) (-1) t
    simp only [neg_one_mul,hsym,charFun_neg] at hu
    have him := Complex.conj_eq_iff_im.mp hu.symm
    have H := charFun_re_cos (μ.map (· + (-(k:ℝ)))) t
    rw [integral_map (by fun_prop) (by fun_prop),charFun_map_add_const] at H
    simpa [sub_eq_add_neg,Complex.mul_re,Complex.exp_re,him,mul_comm] using H.symm
  have : IsFiniteMeasure (volume.restrict (Set.uIoc 0 Real.pi)) :=
    isFiniteMeasure_restrict.2 (by simp [Real.volume_uIoc])
  have hF := intervalIntegral_integral_swap (μ:=μ) (a:=0) (b:=Real.pi)
    (f:=fun t (x:ℝ) => Real.cos (t*(x-(k:ℝ))))
    (show Integrable _ _ from (integrable_const (1:ℝ)).mono' (by fun_prop)
      (ae_of_all _ fun z => by exact Real.abs_cos_le_one _))
  have hg : (∫ x, (∫ t in 0..Real.pi, Real.cos (t*(x-(k:ℝ)))) ∂μ) =
      Real.pi*μ.real {(k:ℝ)} := by
    calc
      _ = ∫ x, Real.pi * ({(k:ℝ)} : Set ℝ).indicator (fun _ => (1:ℝ)) x ∂μ := by
        apply integral_congr_ae
        filter_upwards [hint] with x hx
        obtain ⟨j,rfl⟩ := hx
        by_cases hk : j=k
        · simp [hk]
        · have hne : (j:ℝ)-(k:ℝ)≠0 := sub_ne_zero.mpr (by exact_mod_cast hk)
          have h := cos_affine _ 0 hne
          rw [add_zero,Real.sin_zero,sub_zero,←Int.cast_sub,Real.sin_int_mul_pi,zero_div] at h
          simpa [mul_comm,←Int.cast_sub,hk,Set.indicator_apply] using h
      _ = _ := by rw [integral_const_mul,integral_indicator (MeasurableSet.singleton _),setIntegral_one_eq_measureReal]
  rw [hg] at hF
  simp_rw [hh] at hF
  have H : (∫ t in 0..Real.pi, (charFun μ t).re*Real.cos (k*t)) =
      ∫ t in 0..Real.pi, 2*Real.cos ((Real.pi+t)/3)*Real.cos (k*t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [characteristic_on_interval hrec (by simpa [Set.uIcc_of_le Real.pi_pos.le] using ht)]
  rw [H,cosine_coefficient] at hF
  split_ifs at hF ⊢
  · exact (mul_eq_zero.mp hF.symm).resolve_left Real.pi_ne_zero
  · rw [div_mul_eq_div_div_swap,eq_div_iff Real.pi_ne_zero]
    linarith

end
end DieCritical

namespace DieCritical
open MeasureTheory DieTrees DieTreeLaw
noncomputable section

private theorem payoff_int (t : Tree) : ∃ j : ℤ, payoff t=(j:ℝ) := by
  induction t with
  | one => exact ⟨1,by simp [payoff]⟩
  | two => exact ⟨2,by simp [payoff]⟩
  | fork a b c ha hb hc =>
    obtain ⟨u,hu⟩ := ha
    obtain ⟨v,hv⟩ := hb
    obtain ⟨w,hw⟩ := hc
    exact ⟨-3+u+v+w,by simp [payoff,hu,hv,hw]⟩

theorem tree_integer_atom (k : ℤ) :
    law.real {(k:ℝ)} = if Even k then 0 else 6*Real.sqrt 3/(Real.pi*(9*(k:ℝ)^2-1)) := by
  apply integer_atom symm_law (real_rec_of_complex symm_law (fun t => by simpa using char_rec t)) _ k
  have h := ae_map_mem_range charge (Set.countable_range _).measurableSet treePmf.toMeasure
  filter_upwards [h] with x hx
  obtain ⟨t,rfl⟩ := hx
  obtain ⟨j,hj⟩ := payoff_int t
  exact ⟨2*j-3,by simp [charge,hj]⟩

theorem payoff_atom (z : ℤ) :
    treePmf.toMeasure.real {t : Tree | payoff t=(z:ℝ)} =
      6*Real.sqrt 3/(Real.pi*(9*(2*(z:ℝ)-3)^2-1)) := by
  have h := tree_integer_atom (2*z-3)
  have hn : ¬ Even (2*z-3) := by rintro ⟨y,hy⟩; omega
  rw [if_neg hn] at h
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat] at h
  convert h using 1
  unfold law Measure.real
  rw [Measure.map_apply (Measurable.of_discrete (f:=charge)) (MeasurableSet.singleton _)]
  congr 2
  ext t
  change payoff t=(z:ℝ) ↔ 2*payoff t-3=2*(z:ℝ)-3
  constructor <;> intro h' <;> linarith

end
end DieCritical

namespace DieTreeChrono
open DieTrees DieTreeLaw DieStopped MeasureTheory Filter
open scoped Topology ENNReal
noncomputable section

abbrev Stream := ℕ → Fin 3

def code : Tree → List (Fin 3)
  | .one => [0]
  | .two => [1]
  | .fork a b c => 2 :: (code a ++ code b ++ code c)

theorem unique_code (t u : Tree) (l r : List (Fin 3))
    (h : code t ++ l = code u ++ r) : t=u ∧ l=r := by
  induction t generalizing u l r with
  | one => cases u <;> simp_all [code]
  | two => cases u <;> simp_all [code]
  | fork a b c ha hb hc =>
    cases u with
    | one => simp [code] at h
    | two => simp [code] at h
    | fork x y z =>
      simp only [code,List.cons_append,List.cons.injEq,true_and,List.append_assoc] at h
      obtain ⟨rfl,h₁⟩ := ha x _ _ h
      obtain ⟨rfl,h₂⟩ := hb y _ _ h₁
      obtain ⟨rfl,rfl⟩ := hc z _ _ h₂
      exact ⟨rfl,rfl⟩

def segment (n : ℕ) (ω : Stream) := List.ofFn (DieStream.initialWord n ω)

theorem segment_add (n m : ℕ) (ω : Stream) :
    segment (n+m) ω = segment n ω ++ segment m (fun j => ω (n+j)) := by
  unfold segment; rw [List.ofFn_add]; rfl

def cylinder (t : Tree) : Set Stream :=
  (DieStream.initialWord (code t).length) ⁻¹' {(code t).get}

theorem measurable_cylinder (t : Tree) : MeasurableSet (cylinder t) :=
  (DieStream.prefix_law (by decide : 0<3) _).measurable (MeasurableSet.singleton _)

theorem prefix_eq {t : Tree} {ω : Stream} (h : ω∈cylinder t) :
    segment (code t).length ω=code t := by
  change DieStream.initialWord (code t).length ω = (code t).get at h
  simp [segment,h,List.ofFn_get]

private theorem extend_segment {t : Tree} {ω : Stream} (h : ω∈cylinder t) {N : ℕ}
    (hn : (code t).length≤N) : ∃ l, segment N ω=code t++l := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [segment_add,prefix_eq h]
  exact ⟨_,rfl⟩

theorem disjoint_cylinders : Pairwise (fun t u => Disjoint (cylinder t) (cylinder u)) := by
  intro t u htu
  apply Set.disjoint_left.mpr
  intro ω ht hu
  let N := (code t).length + (code u).length
  obtain ⟨l,hl⟩ := extend_segment ht (N:=N) (by dsimp [N]; omega)
  obtain ⟨r,hr⟩ := extend_segment hu (N:=N) (by dsimp [N]; omega)
  exact htu (unique_code _ _ _ _ (hl.symm.trans hr)).1

private theorem weight_length (t : Tree) : w t = ((3:ℝ)⁻¹)^(code t).length := by
  induction t with
  | one => norm_num [w,code]
  | two => norm_num [w,code]
  | fork a b c ha hb hc =>
    simp only [w,code,List.length_cons,List.length_append,ha,hb,hc,pow_succ,pow_add]
    ring

theorem probability_cylinder (t : Tree) :
    DieStream.law 3 (cylinder t)=ENNReal.ofReal (w t) := by
  have := DieStream.atom_prob (by decide : 0<3)
  have hp := DieStream.prefix_law (by decide : 0<3) (code t).length
  rw [cylinder,hp.measure_preimage (MeasurableSet.singleton _).nullMeasurableSet,Measure.pi_singleton]
  simp [DieStream.atom_singleton,weight_length,ENNReal.inv_pow]

theorem ae_code : ∀ᵐ ω ∂DieStream.law 3, ∃ t : Tree, ω∈cylinder t := by
  have := DieStream.prob (by decide : 0<3)
  have H : (⋃ t, cylinder t) ∈ ae (DieStream.law 3) := by
    apply (mem_ae_iff_prob_eq_one (MeasurableSet.iUnion measurable_cylinder)).2
    rw [measure_iUnion disjoint_cylinders measurable_cylinder]
    simp_rw [probability_cylinder]
    simpa [ENNReal.ofReal] using (ENNReal.hasSum_coe.2 (mass_one.toNNReal (fun t => (wpos t).le))).tsum_eq
  filter_upwards [H] with ω hω
  exact Set.mem_iUnion.mp hω

private def game : List (Fin 3) → ℕ → ℝ
  | [],_ => 0
  | i::l,s => alive s * gain 2 (i.val+1) + game l (move 2 s (i.val+1))

private theorem game_zero (l : List (Fin 3)) : game l 0=0 := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [game,alive,move,ih]

private theorem game_code (t : Tree) (l : List (Fin 3)) (s : ℕ) :
    game (code t++l) (s+1) = payoff t + game l s := by
  induction t generalizing l s with
  | one => simp [code,game,alive,move,children,gain,payoff]
  | two => simp [code,game,alive,move,children,gain,payoff]
  | fork a b c ha hb hc =>
    simp only [code,List.cons_append,List.append_assoc,game]
    norm_num [alive,gain,move,children]
    change -3 + game (code a ++ (code b ++ (code c ++ l))) ((s+2)+1) =
      -3 + payoff a + payoff b + payoff c + game l s
    rw [ha _ (s+2),hb _ (s+1),hc _ s]
    ring

private theorem pay_segment (n s : ℕ) (ω : Stream) :
    DieStream.pay 2 (gain 2) n s ω=game (segment n ω) s := by
  induction n generalizing ω s with
  | zero => rfl
  | succ n ih =>
    rw [segment,List.ofFn_succ]
    change _ + DieStream.pay 2 (gain 2) n (move 2 s ((ω 0).val+1)) (fun i => ω (i+1)) = _ + _
    rw [ih]; rfl

theorem pay_eventually {t : Tree} {ω : Stream} (h : ω∈cylinder t) :
    ∀ᶠ n in atTop, DieStream.pay 2 (gain 2) n 1 ω = payoff t := by
  filter_upwards [eventually_ge_atTop (code t).length] with n hn
  obtain ⟨l,hl⟩ := extend_segment h hn
  rw [pay_segment,hl,game_code t l 0,game_zero,add_zero]

def terminal (ω : Stream) : ℝ := limsup (fun n => DieStream.pay 2 (gain 2) n 1 ω) atTop

theorem measurable_terminal : Measurable terminal := by
  apply Measurable.limsup
  intro n
  exact (Measurable.of_discrete (f:=pathPay (n:=3) 2 (gain 2) n 1)).comp
    (DieStream.prefix_law (by decide : 0<3) n).measurable

theorem terminal_on_code {t : Tree} {ω : Stream} (h : ω∈cylinder t) : terminal ω=payoff t := by
  apply Filter.Tendsto.limsup_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [pay_eventually h] with n hn
  exact hn.symm

theorem ae_eventually_terminal :
    ∀ᵐ ω ∂DieStream.law 3, ∀ᶠ n in atTop, DieStream.pay 2 (gain 2) n 1 ω=terminal ω := by
  filter_upwards [ae_code] with ω h
  obtain ⟨t,ht⟩ := h
  simpa only [terminal_on_code ht] using pay_eventually ht

theorem terminal_law : (DieStream.law 3).map terminal=treePmf.toMeasure.map payoff := by
  classical
  ext S hS
  let C (t : Tree) := if payoff t ∈ S then cylinder t else ∅
  have hm (t : Tree) : MeasurableSet (C t) := by
    unfold C; split_ifs <;> simp [measurable_cylinder]
  have hsub (t : Tree) : C t ⊆ cylinder t := by unfold C; split_ifs <;> simp
  have hd : Pairwise (fun t u => Disjoint (C t) (C u)) :=
    fun t u htu => (disjoint_cylinders htu).mono (hsub t) (hsub u)
  have he : terminal ⁻¹' S =ᵐ[DieStream.law 3] ⋃ t, C t := by
    filter_upwards [ae_code] with ω hω
    obtain ⟨t,ht⟩ := hω
    apply propext
    change terminal ω∈S ↔ ω∈⋃ u, C u
    constructor
    · intro h
      have hh : payoff t ∈ S := (terminal_on_code ht) ▸ h
      exact Set.mem_iUnion.mpr ⟨t,by simpa [C,hh] using ht⟩
    · intro h; obtain ⟨u,hu⟩ := Set.mem_iUnion.mp h
      have hp : payoff u ∈ S := by by_contra h'; simp [C,h'] at hu
      change terminal ω ∈ S
      simpa [terminal_on_code (hsub u hu)] using hp
  rw [Measure.map_apply measurable_terminal hS,measure_congr he,measure_iUnion hd hm,
    Measure.map_apply Measurable.of_discrete hS, PMF.toMeasure_apply _ MeasurableSet.of_discrete]
  apply tsum_congr; intro t
  by_cases hh : payoff t∈S
  · simp [C,hh,probability_cylinder]; rfl
  · simp [C,hh]

def stoppedPay (ω : Stream) :=
  DieStream.pay 2 (gain 2) (DieStream.firstHit 2 1 ω) 1 ω

theorem terminal_eq_stopped {ω : Stream} (hω : ω ∈ DieStream.terminates 2 1) :
    terminal ω = stoppedPay ω := by
  have H := DieStream.firstHit_spec 2 1 ω hω
  apply Filter.Tendsto.limsup_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (DieStream.firstHit 2 1 ω)] with n hn
  induction n,hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hz : DieStream.remaining 2 n 1 (DieStream.initialWord n ω)=0 := DieStream.empty_mono 2 1 hn H.2.1
    rw [DieStream.pay_step,hz,alive,if_pos rfl,zero_mul,add_zero,←ih]

theorem ae_terminates : ∀ᵐ ω ∂DieStream.law 3, ω ∈ DieStream.terminates 2 1 := by
  have := DieStream.prob (by decide : 0<3)
  apply (mem_ae_iff_prob_eq_one (DieStream.measurable_terminates 2 1)).2
  have hh := DieStream.termination_probability (n:=3) (k:=2) (by decide) (by decide)
  rw [(DieExtinction.q_eq_one_iff (by decide : 1≤2) (by decide : 2≤3)).2 (by decide)] at hh
  rw [←ofReal_measureReal (measure_ne_top (DieStream.law 3) _),hh,ENNReal.ofReal_one]

theorem stopped_eq_terminal : stoppedPay =ᵐ[DieStream.law 3] terminal :=
  ae_terminates.mono (fun _ h => (terminal_eq_stopped h).symm)

theorem stopped_law : (DieStream.law 3).map stoppedPay = treePmf.toMeasure.map payoff :=
  (Measure.map_congr stopped_eq_terminal).trans terminal_law

theorem stopped_event (S : Set ℝ) (hS : MeasurableSet S) :
    (DieStream.law 3).real (stoppedPay ⁻¹' S) = treePmf.toMeasure.real (payoff ⁻¹' S) := by
  have hm : AEMeasurable stoppedPay (DieStream.law 3) :=
    measurable_terminal.aemeasurable.congr stopped_eq_terminal.symm
  have h := congrArg (fun P : Measure ℝ => P S) stopped_law
  rw [Measure.map_apply_of_aemeasurable hm hS, Measure.map_apply Measurable.of_discrete hS] at h
  exact congrArg ENNReal.toReal h

theorem stopped_atom (z : ℤ) :
    (DieStream.law 3).real {ω : Stream | stoppedPay ω=(z:ℝ)} =
      6*Real.sqrt 3/(Real.pi*(9*(2*(z:ℝ)-3)^2-1)) :=
  (stopped_event {(z:ℝ)} (MeasurableSet.singleton _)).trans (DieCritical.payoff_atom z)

theorem integral_charge (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, f (stoppedPay ω) ∂DieStream.law 3) =
      ∫⁻ y, f ((y+3)/2) ∂DieTreeLaw.law := by
  have hm : AEMeasurable stoppedPay (DieStream.law 3) :=
    measurable_terminal.aemeasurable.congr stopped_eq_terminal.symm
  rw [←lintegral_map' hf.aemeasurable hm,stopped_law,lintegral_map hf Measurable.of_discrete,
    DieTreeLaw.law,lintegral_map (f:=fun y : ℝ => f ((y+3)/2))
      (show Measurable (fun y : ℝ => f ((y+3)/2)) from hf.comp (by fun_prop)) Measurable.of_discrete]
  apply lintegral_congr; intro t; congr 1; unfold charge; ring

theorem stopped_both_tails :
    (∫⁻ ω, ENNReal.ofReal (stoppedPay ω) ∂DieStream.law 3)=⊤ ∧
    (∫⁻ ω, ENNReal.ofReal (-stoppedPay ω) ∂DieStream.law 3)=⊤ := by
  rw [integral_charge ENNReal.ofReal (by fun_prop),
    integral_charge (fun x => ENNReal.ofReal (-x)) (by fun_prop)]
  exact DieCritical.payoff_both_tails DieTreeLaw.symm_law
    (DieCritical.real_rec_of_complex DieTreeLaw.symm_law (fun t => by simpa using DieTreeLaw.char_rec t))

theorem ae_stopped_sum :
    ∀ᵐ ω ∂DieStream.law 3, stoppedPay ω =
      ∑ i : Fin (DieStream.firstHit 2 1 ω), gain 2 ((ω i).val+1) :=
  ae_terminates.mono (fun ω h => DieStream.pay_firstHit 2 1 ω h (gain 2))

end
end DieTreeChrono

namespace DieZeroDrift
open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
noncomputable section

private def walk {Ω : Type*} (X : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ range (N+1), X j ω

private theorem increment {Ω : Type*} (X : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    walk X (N+1) ω - walk X N ω = X (N+1) ω := by simp [walk,sum_range_succ]

private theorem centered_martingale {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hm : ∀ j, StronglyMeasurable (X j))
    (hi : ∀ j, Integrable (X j) P) (hmean : ∀ j, (∫ ω, X j ω ∂P) = 0)
    (hind : iIndepFun X P) : Martingale (walk X) (Filtration.natural X hm) P := by
  let F := Filtration.natural X hm
  have ha : StronglyAdapted F X := Filtration.stronglyAdapted_natural hm
  apply martingale_of_condExp_sub_eq_zero_nat
  · intro N
    exact Finset.stronglyMeasurable_fun_sum _ fun i hi =>
      (ha i).mono (F.mono (Nat.le_of_lt_succ (mem_range.mp hi)))
  · intro N
    exact integrable_finsetSum _ fun i _ => hi i
  · intro N
    rw [show walk X (N+1) - walk X N = X (N+1) by funext ω; exact increment X N ω]
    change _ =ᵐ[P] fun _ => (0:ℝ)
    simpa [hmean] using hind.condExp_natural_ae_eq_of_lt hm (Nat.lt_succ_self N)

private theorem unbounded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hm : ∀ j, StronglyMeasurable (X j))
    (hi : ∀ j, Integrable (X j) P) (hmean : ∀ j, (∫ ω, X j ω ∂P) = 0)
    (hind : iIndepFun X P) (R : ℝ≥0) (hR : ∀ j ω, |X j ω| ≤ R)
    (hinc : ∀ᵐ ω ∂P, ¬Tendsto (fun j => X (j+1) ω) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ¬BddAbove (Set.range fun N => walk X N ω) ∧
      ¬BddBelow (Set.range fun N => walk X N ω) := by
  have hmart := centered_martingale hm hi hmean hind
  have hbd : ∀ᵐ ω ∂P, ∀ i, |walk X (i+1) ω - walk X i ω| ≤ R :=
    ae_of_all _ fun ω i => by rw [increment]; exact hR _ _
  filter_upwards [hmart.submartingale.bddAbove_iff_exists_tendsto hbd,
    hmart.bddAbove_range_iff_bddBelow_range hbd,hinc] with ω hc hAB hinc
  suffices H : ¬ BddAbove (Set.range fun N => walk X N ω) from ⟨H,fun h => H (hAB.mpr h)⟩
  intro h
  obtain ⟨L,hL⟩ := hc.mp h
  apply hinc
  have hdiff := (hL.comp (tendsto_add_atTop_nat 1)).sub hL
  simpa only [Function.comp_apply,sub_self,increment] using hdiff

private theorem infinitely_often_face {n : ℕ} (hn : 0<n) (x : Fin n) :
    ∀ᵐ ω ∂DieStream.law n, ∃ᶠ j : ℕ in atTop, ω (j+1) = x := by
  let := DieStream.prob hn
  let s (j : ℕ) : Set (ℕ → Fin n) := (fun ω => ω (j+1)) ⁻¹' {x}
  have hm j : MeasurableSet (s j) := (measurable_pi_apply _) (measurableSet_singleton _)
  have hi : iIndepSet s (DieStream.law n) := by
    apply (iIndepSet_iff_meas_biInter hm).mpr
    intro k
    have h := (DieStream.iid hn).precomp Nat.succ_injective
    exact h.meas_biInter fun i _ => ⟨{x},measurableSet_singleton _,rfl⟩
  have hp j : DieStream.law n (s j) = (n:ℝ≥0∞)⁻¹ :=
    ((DieStream.coordinate hn (j+1)).measure_preimage (measurableSet_singleton x).nullMeasurableSet).trans
      (DieStream.atom_singleton x)
  have hlim := measure_limsup_eq_one hm hi (by simp only [hp]; exact ENNReal.tsum_const_eq_top_of_ne_zero (by simp))
  have hmem := (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hm)).mpr hlim
  filter_upwards [hmem] with ω hω
  exact (mem_limsup_iff_frequently_mem (s:=s) (a:=ω)).mp hω

/-- A centered, nonzero reward on a uniform finite die has almost surely unbounded
positive and negative partial sums. This conclusion also holds on any survival event. -/
theorem oscillation {n : ℕ} (hn : 0<n) (w : Fin n → ℝ) (hmean : DieDriftLaw.mean w = 0)
    (hw : ∃ x, w x ≠ 0) : ∀ᵐ ω ∂DieStream.law n,
      ¬BddAbove (Set.range fun N => DieDriftLaw.partialSum w N ω) ∧
      ¬BddBelow (Set.range fun N => DieDriftLaw.partialSum w N ω) := by
  let := DieStream.prob hn
  let X (j : ℕ) (ω : ℕ → Fin n) := w (ω j)
  have hm j : StronglyMeasurable (X j) := ((measurable_of_countable w).comp
    (measurable_pi_apply j)).stronglyMeasurable
  let := DieStream.atom_prob hn
  have hi j : Integrable (X j) (DieStream.law n) :=
    (DieStream.coordinate hn j).integrable_comp_of_integrable (Integrable.of_finite (f:=w))
  have hex j : (∫ ω, X j ω ∂DieStream.law n) = 0 := by
    change (∫ ω, w (ω j) ∂DieStream.law n) = _
    rw [←integral_map (DieStream.coordinate hn j).measurable.aemeasurable
      (measurable_of_countable w).aestronglyMeasurable,(DieStream.coordinate hn j).map_eq,
      integral_fintype Integrable.of_finite]
    simpa [Measure.real,DieStream.atom_singleton,smul_eq_mul,←mul_sum,DieDriftLaw.mean,div_eq_inv_mul]
      using hmean
  have hind : iIndepFun X (DieStream.law n) := (DieStream.iid hn).comp (fun _ => w)
    (fun _ => measurable_of_countable w)
  obtain ⟨x,hx⟩ := hw
  have hinc : ∀ᵐ ω ∂DieStream.law n, ¬Tendsto (fun j => X (j+1) ω) atTop (𝓝 0) := by
    filter_upwards [infinitely_often_face hn x] with ω hω ht
    apply hω
    have ht' := ht.eventually (isOpen_compl_singleton.mem_nhds (x:=0) (by simpa using hx.symm))
    filter_upwards [ht'] with j hj hjx
    exact hj (by simp [X,hjx])
  let R : ℝ≥0 := ∑ i, ‖w i‖₊
  have hR j ω : |X j ω| ≤ (R:ℝ) := by
    change (‖w (ω j)‖₊ : ℝ) ≤ (R:ℝ)
    have hr : ‖w (ω j)‖₊ ≤ R := single_le_sum (f:=fun i => ‖w i‖₊) (fun _ _ => bot_le) (mem_univ (ω j))
    exact_mod_cast hr
  have hsub (ω : ℕ → Fin n) :
      Set.range (fun N => walk X N ω) ⊆ Set.range (fun N => DieDriftLaw.partialSum w N ω) := by
    rintro _ ⟨N,rfl⟩
    exact ⟨N+1,Fin.sum_univ_eq_sum_range (fun j => w (ω j)) (N+1)⟩
  filter_upwards [unbounded hm hi hex hind R hR hinc] with ω hω
  exact ⟨fun h => hω.1 (h.mono (hsub ω)),fun h => hω.2 (h.mono (hsub ω))⟩

private theorem extreme_limits (f : ℕ → ℝ) (hu : ¬BddAbove (Set.range f))
    (hl : ¬BddBelow (Set.range f)) :
    limsup (fun j => (f j : EReal)) atTop = ⊤ ∧ liminf (fun j => (f j : EReal)) atTop = ⊥ := by
  have hhi (x : ℝ) : ∃ᶠ j : ℕ in atTop, x < f j := by
    intro h
    exact hu (isBoundedUnder_of_eventually_le (h.mono fun _ => le_of_not_gt)).bddAbove_range
  have hlo (x : ℝ) : ∃ᶠ j : ℕ in atTop, f j < x := by
    intro h
    exact hl (isBoundedUnder_of_eventually_ge (h.mono fun _ => le_of_not_gt)).bddBelow_range
  constructor
  · apply (EReal.eq_top_iff_forall_lt _).mpr
    intro x
    have h : ((x+1:ℝ):EReal) ≤ limsup (fun j => (f j:EReal)) atTop :=
      le_limsup_of_frequently_le' ((hhi (x+1)).mono fun j hj => EReal.coe_le_coe_iff.mpr hj.le)
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) h
  · apply (EReal.eq_bot_iff_forall_lt _).mpr
    intro x
    have h : liminf (fun j => (f j:EReal)) atTop ≤ ((x-1:ℝ):EReal) :=
      liminf_le_of_frequently_le' ((hlo (x-1)).mono fun j hj => EReal.coe_le_coe_iff.mpr hj.le)
    exact lt_of_le_of_lt h (EReal.coe_lt_coe_iff.mpr (by linarith))

theorem no_extended_limit {n : ℕ} (hn : 0<n) (w : Fin n → ℝ) (hmean : DieDriftLaw.mean w = 0)
    (hw : ∃ x, w x ≠ 0) : ∀ᵐ ω ∂DieStream.law n,
      let S := fun N => (DieDriftLaw.partialSum w N ω : EReal)
      limsup S atTop = ⊤ ∧ liminf S atTop = ⊥ ∧ ¬∃ y : EReal, Tendsto S atTop (𝓝 y) := by
  filter_upwards [oscillation hn w hmean hw] with ω hω
  obtain ⟨ht,hb⟩ := extreme_limits _ hω.1 hω.2
  refine ⟨ht,hb,?_⟩
  rintro ⟨y,hy⟩
  exact top_ne_bot (ht.symm.trans (hy.limsup_eq.trans (hy.liminf_eq.symm.trans hb)))

end
end DieZeroDrift

namespace DieAnswer
open DieStopped DieDriftLaw
open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

noncomputable section


theorem threshold_iff (n k : ℕ) : n*(n+1)<2*k*(k+1) ↔ threshold n ≤ k := by
  have eqv : n*(n+1)<2*k*(k+1) ↔ 2*n*(n+1)+1 < (2*k+1)^2 := by
    constructor <;> intro h <;> nlinarith
  rw [eqv,← Nat.sqrt_lt']
  unfold threshold
  omega

theorem threshold_valid {n : ℕ} (h : 0<n) : 1≤threshold n ∧ threshold n≤n := by
  constructor
  · by_contra! he
    have H := (threshold_iff n 0).mpr (by omega)
    omega
  · apply (threshold_iff n n).mp
    nlinarith



theorem mean_score {n k : ℕ} (hk : k≤n) : mean (score (n:=n) k) = drift n k := by
  have e : mean (score (n:=n) k) = uniform n (gain k) := by
    simp only [mean,score,uniform]
    rw [Fin.sum_univ_eq_sum_range (fun i => gain k (i+1))]
  rw [e]
  exact DieStopped.mean_gain hk

theorem prefixes {n : ℕ} (hn : 0<n) : UniformPrefixes (DieStream.law n) :=
  fun N f => DieStream.integral_prefix hn N f

open DieStream

/-- The gain on rolls strictly before extinction, including the roll which empties the queue.
The value on paths which never stop is specified as a nonnegative extended amount. -/


theorem termination_measurable (n k : ℕ) : MeasurableSet (terminates (n:=n) k 1) := by
  have H : terminates (n:=n) k 1 = {ω | lifetime k 1 ω ≠ ⊤} := by
    ext ω; exact (lifetime_finite_iff k 1 ω).symm
  rw [H]
  exact ((measurable_lifetime k 1) (measurableSet_singleton ⊤)).compl

theorem lifetime_value {n : ℕ} (k : ℕ) (ω : ℕ → Fin n) :
    onInfinite (terminates k 1)ᶜ ⊤ (fun v => (firstHit k 1 v : ℝ≥0∞)) ω = lifetime k 1 ω := by
  classical
  by_cases ht : ω ∈ terminates k 1
  · simpa [onInfinite,ht] using (firstHit_spec k 1 ω ht).1.symm
  · have hf : lifetime k 1 ω = ⊤ := by
      by_contra H
      exact ht ((lifetime_finite_iff k 1 ω).mp H)
    simp [onInfinite,ht,hf]

theorem signed_terminal {n k : ℕ} (hk : k<n) (sgn : ℝ) (hd : 0<sgn*drift n k) :
    (∫⁻ ω, terminalPart (n:=n) k (-sgn) 0 ω ∂law n)<⊤ ∧
      (∫⁻ ω, terminalPart (n:=n) k sgn ⊤ ω ∂law n)=⊤ := by
  let w (x : Fin n) := sgn * score k x
  have hm : mean w = sgn * drift n k := by
    rw [←mean_score hk.le]
    simp only [w,mean,←Finset.mul_sum]
    ring
  have hs (N) (ω : ℕ → Fin n) : partialSum w N ω = sgn * partialSum (score k) N ω := by
    simp [w,partialSum,Finset.mul_sum]
  have hl : (∫⁻ ω, onInfinite (terminates k 1)ᶜ ⊤
      (fun v => (firstHit k 1 v : ℝ≥0∞)) ω ∂law n) = ⊤ := by
    simpa only [lifetime_value] using infinite_lifetime_mean hk
  have h := terminal_extended (by omega : 0<n) (prefixes (by omega : 0<n)) w (hm.symm ▸ hd)
    (terminates k 1)ᶜ (termination_measurable n k).compl (measurable_firstHit k 1) hl
  simpa only [terminalPart,hs,neg_mul] using h

end
end DieAnswer

namespace DieFinite
open MeasureTheory Filter DieStopped DieStream DieAnswer DieDriftLaw
open scoped ENNReal Topology
noncomputable section





private theorem finite_part {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hf : Integrable f μ) : (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ)<⊤ :=
  (lintegral_mono (fun ω => ENNReal.ofReal_le_ofReal (show f ω ≤ ‖f ω‖ from le_abs_self _))).trans_lt
    ((hasFiniteIntegral_iff_norm _).1 hf.hasFiniteIntegral)

private theorem nonzero_drift {n k : ℕ} (hk : k<n) (hd : drift n k ≠ 0)
    (ht : ∀ᵐ ω ∂law n, ω∈terminates k 1) (hi : Integrable (cash (n:=n) k) (law n)) : False := by
  let d := drift n k
  have H := (signed_terminal hk d (mul_self_pos.mpr hd)).2
  have he : terminalPart k d ⊤ =ᵐ[law n] fun ω => ENNReal.ofReal (d*cash k ω) := by
    filter_upwards [ht] with ω hω
    have hh := pay_firstHit k 1 ω hω (gain k)
    simp [terminalPart,onInfinite,hω,cash,hh,partialSum,score]
  have hlt := finite_part (hi.const_mul d)
  rw [lintegral_congr_ae he] at H
  exact hlt.ne H

theorem integrable_and_terminates_only_all {n k : ℕ} (hk : 1≤k) (hkn : k≤n)
    (ht : ∀ᵐ ω ∂law n, ω∈terminates k 1) (hi : Integrable (cash (n:=n) k) (law n)) : k=n := by
  by_contra hne
  have hlt : k<n := lt_of_le_of_ne hkn hne
  by_cases hd : drift n k=0
  · have := prob (show 0<n by omega)
    have hprob := (mem_ae_iff_prob_eq_one (measurable_terminates (n:=n) k 1)).mp ht
    have hq := termination_probability (show 0<n by omega) hkn
    rw [measureReal_def,hprob,ENNReal.toReal_one] at hq
    have hlast := (DieExtinction.q_eq_one_iff hk hkn).1 hq.symm
    have hn : n=k+1 := by omega
    subst n
    have hd' : drift (k+1) k = ((k:ℝ)-2)/2 := by
      unfold drift
      push_cast
      field_simp [show (k:ℝ)+1 ≠0 by positivity]
      ring
    rw [hd'] at hd
    have hk' : k=2 := by exact_mod_cast (show (k:ℝ)=2 by linarith)
    subst k
    have hh := DieTreeChrono.stopped_both_tails.1
    exact (finite_part hi).ne hh
  · exact nonzero_drift hlt hd ht hi

private theorem all_win_first {n : ℕ} (ω : ℕ → Fin n) :
    ω∈terminates n 1 ∧ firstHit n 1 ω=1 := by
  have h : ω∈emptyAt n 1 1 := by
    change move n 1 ((ω 0).val+1)=0
    simp [move,children,Nat.succ_le_of_lt (ω 0).isLt]
  have ht : ω∈terminates n 1 := Set.mem_iUnion.mpr ⟨1,h⟩
  obtain ⟨_,hM,hmin⟩ := firstHit_spec n 1 ω ht
  refine ⟨ht,?_⟩
  have h0 : firstHit n 1 ω ≠ 0 := by
    intro hz; rw [hz] at hM; exact (by decide : (1:ℕ)≠0) hM
  by_contra! he
  exact hmin 1 (by omega) h

theorem all_win_cash {n : ℕ} (hn : 0<n) :
    (∀ᵐ ω ∂law n, ω∈terminates n 1) ∧ Integrable (cash (n:=n) n) (law n) ∧
    (∫ ω, cash n ω ∂law n) = ((n:ℝ)+1)/2 := by
  refine ⟨ae_of_all _ fun ω => (all_win_first ω).1,?_⟩
  have he : cash (n:=n) n = pay n (gain n) 1 1 := by
    funext ω; simp [cash,(all_win_first ω).2]
  rw [he]
  exact ⟨integrable_prefix hn 1 _,(pay_integral hn n (gain n) 1 1).trans (all_win_one_roll hn 0).2⟩

theorem finitePositive_iff {n k : ℕ} (hk : 1≤k) (hkn : k≤n) : finitePositive n k ↔ k=n := by
  constructor
  · rintro ⟨ht,hi,_⟩; exact integrable_and_terminates_only_all hk hkn ht hi
  · rintro rfl
    obtain ⟨ht,hi,hv⟩ := all_win_cash (show 0<k by omega)
    exact ⟨ht,hi,hv ▸ by positivity⟩
end
end DieFinite

end OMA.S_mo_379086

open OMA.S_mo_379086
open DieStopped DieStream DieAnswer DieFinite

theorem OMA.solution : type_of% @OMA.S_mo_379086.main := by
  refine ⟨?_,?_,DieTreeChrono.stopped_atom,DieTreeChrono.stopped_both_tails⟩
  · intro n k hk hkn
    have hn : 0<n := by omega
    have he := termination_probability hn hkn
    refine ⟨DieFinite.finitePositive_iff hk hkn,he,(by rw [he]; exact DieExtinction.q_eq_one_iff hk hkn),
      ?_,infinite_lifetime_mean,fun h s hsgn => signed_terminal h s hsgn,?_⟩
    · intro N
      rw [pay_integral hn]
      exact (dollars_pos hn hkn N 0).trans (threshold_iff n k)
    · intro hd
      apply DieZeroDrift.no_extended_limit hn (score k) ((mean_score hkn).trans hd)
      exact ⟨⟨0,hn⟩,by simp [score,gain,hk]⟩
  · intro n hn
    obtain ⟨h1,h2⟩ := threshold_valid hn
    refine ⟨h1,h2,fun N => ?_⟩
    rw [pay_integral hn]
    exact (all_win_one_roll hn N).2
