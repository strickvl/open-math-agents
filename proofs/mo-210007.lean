import OMAStatements.S_mo_210007

namespace OMA.S_mo_210007

namespace AntiStationary

/-- States 0 and 1 both have empty queues. The anti-customer waits at the node in
state 0 and is in transit in state 1. State k+1 has k customers and the anti-customer in transit. -/










theorem balance_iff_local {lam mu α v : ℝ} {p : ℕ→ℝ} :
    Balance lam mu α v p ↔ (p 0*(v+lam) = p 1*α ∧
      ∀ k : ℕ, p (k+1)*lam = p (k+2)*(mu+α)) := by
  constructor
  · intro h
    refine ⟨h.at_zero,?_⟩
    intro k
    induction k with
    | zero => nlinarith only [h.at_zero,h.at_one]
    | succ k ih =>
      change p (k+2)*lam=p (k+3)*(mu+α)
      nlinarith only [h.interior k,ih]
  · rintro ⟨hz,hk⟩
    exact ⟨hz,by nlinarith only [hz,hk 0],fun k => by nlinarith only [hk k,hk (k+1)]⟩

theorem shape {lam mu α v : ℝ} {p : ℕ→ℝ} (hv : 0<v+lam) (hd : 0 < mu+α)
    (h : Balance lam mu α v p) :
    p 0 = theta lam α v * p 1 ∧ ∀ k : ℕ,p (k+1)=rho lam mu α ^ k * p 1 := by
  obtain ⟨hz,hk⟩ := balance_iff_local.mp h
  constructor
  · unfold theta; field_simp; linarith only [hz]
  · intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        p (k+2) = rho lam mu α * p (k+1) := by
          dsimp [rho]; field_simp; linarith only [hk k]
        _ = _ := by rw [ih,pow_succ]; ring

theorem Z_pos {lam mu α v : ℝ} (hα : 0≤α) (hv : 0<v+lam) (hd : 0 < mu+α)
    (hstab : lam < mu+α) : 0<Z lam mu α v := by
  have hρ : rho lam mu α < 1 := (div_lt_one hd).mpr hstab
  exact add_pos_of_nonneg_of_pos (div_nonneg hα hv.le) (one_div_pos.mpr (sub_pos.mpr hρ))

theorem law_stationary {lam mu α v : ℝ} (hl : 0≤lam) (hα : 0≤α)
    (hv : 0<v+lam) (hd : 0 < mu+α) (hstab : lam < mu+α) :
    Stationary lam mu α v (law lam mu α v) := by
  have hρ : 0≤rho lam mu α := div_nonneg hl hd.le
  have hρ' : rho lam mu α < 1 := (div_lt_one hd).mpr hstab
  have hθ : 0≤theta lam α v := div_nonneg hα hv.le
  have hz := Z_pos hα hv hd hstab
  constructor
  · intro k
    cases k with
    | zero => exact div_nonneg hθ hz.le
    | succ k => exact div_nonneg (pow_nonneg hρ k) hz.le
  · have tail := (hasSum_geometric_of_lt_one hρ hρ').div_const (Z lam mu α v)
    have all := (hasSum_nat_add_iff (f:=law lam mu α v) 1).mp tail
    simp only [Finset.sum_range_one,law] at all
    have he : (1-rho lam mu α)⁻¹/Z lam mu α v + theta lam α v/Z lam mu α v = 1 := by
      rw [←add_div,div_eq_iff hz.ne']
      simp [Z,add_comm,one_div]
    rwa [he] at all
  · apply balance_iff_local.mpr
    constructor
    · simp only [law,pow_zero,theta]
      field_simp
    · intro k
      simp only [law,pow_succ]
      unfold rho
      field_simp

private theorem base_ne_zero {lam mu α v : ℝ} {p : ℕ→ℝ}
    (hv : 0<v+lam) (hd : 0 < mu+α) (hp : Stationary lam mu α v p) : p 1≠0 := by
  intro h
  obtain ⟨hz,hs⟩ := shape hv hd hp.balance
  have he : p = fun _ => 0 := by
    funext k
    cases k with
    | zero => simp [hz,h]
    | succ k => simp [hs k,h]
  have hm : HasSum p 0 := by rw [he]; exact hasSum_zero
  exact one_ne_zero (hp.mass.unique hm)

theorem necessary {lam mu α v : ℝ} {p : ℕ→ℝ}
    (hv : 0<v+lam) (hd : 0 < mu+α) (hp : Stationary lam mu α v p) : lam < mu+α := by
  have hne := base_ne_zero hv hd hp
  have hs := (shape hv hd hp.balance).2
  have ht := (summable_nat_add_iff (f:=p) 1).mpr hp.mass.summable
  have hg : Summable (fun k : ℕ => rho lam mu α ^ k) :=
    (ht.mul_right (p 1)⁻¹).congr fun k => by rw [hs]; field_simp
  have hnorm := summable_geometric_iff_norm_lt_one.mp hg
  have hlt : rho lam mu α < 1 := (le_abs_self _).trans_lt hnorm
  exact (div_lt_one hd).mp hlt

theorem stationary_iff {lam mu α v : ℝ} {p : ℕ→ℝ} (hl : 0≤lam) (hα : 0≤α)
    (hv : 0<v+lam) (hd : 0 < mu+α) :
    Stationary lam mu α v p ↔ lam < mu+α ∧ p=law lam mu α v := by
  constructor
  · intro hp
    have ht := necessary hv hd hp
    have hρ : 0≤rho lam mu α := div_nonneg hl hd.le
    have hρ' : rho lam mu α < 1 := (div_lt_one hd).mpr ht
    have hz := Z_pos hα hv hd ht
    obtain ⟨h0,hs⟩ := shape hv hd hp.balance
    have tail : HasSum (fun k : ℕ => p (k+1)) ((1-rho lam mu α)⁻¹ * p 1) := by
      rw [show (fun k : ℕ => p (k+1)) = (fun k : ℕ => rho lam mu α ^ k * p 1) from funext hs]
      exact (hasSum_geometric_of_lt_one hρ hρ').mul_right (p 1)
    have mass := ((hasSum_nat_add_iff (f:=p) 1).mp tail).unique hp.mass
    simp only [Finset.sum_range_one,h0] at mass
    have hbase : p 1 = 1/Z lam mu α v := by
      apply (eq_div_iff hz.ne').mpr
      simp only [Z,one_div]; nlinarith only [mass]
    refine ⟨ht,?_⟩
    funext k
    cases k with
    | zero => rw [h0,hbase]; simp only [law,div_eq_mul_inv,one_mul]
    | succ k => rw [hs k,hbase]; simp only [law,div_eq_mul_inv,one_mul]
  · rintro ⟨ht,rfl⟩
    exact law_stationary hl hα hv hd ht

theorem exists_stationary_iff {lam mu α v : ℝ} (hl : 0≤lam) (hα : 0≤α)
    (hv : 0<v+lam) (hd : 0 < mu+α) :
    (∃ p, Stationary lam mu α v p) ↔ lam < mu+α :=
  ⟨fun ⟨_,hp⟩ => necessary hv hd hp,fun h => ⟨_,law_stationary hl hα hv hd h⟩⟩

end AntiStationary

namespace AntiFlux
open AntiStationary
noncomputable section






theorem busy_law {lam mu α v : ℝ} (hl : 0 ≤ lam) (hd : 0 < mu+α) (hs : lam < mu+α) :
    busy (law lam mu α v) = rho lam mu α/(1-rho lam mu α)/Z lam mu α v := by
  have h0 : 0 ≤ rho lam mu α := div_nonneg hl hd.le
  have h1 : rho lam mu α < 1 := (div_lt_one hd).mpr hs
  have h := ((hasSum_geometric_of_lt_one h0 h1).mul_right (rho lam mu α)).div_const (Z lam mu α v)
  unfold busy
  simpa only [law,pow_succ,div_eq_mul_inv,one_mul,mul_comm (1-rho lam mu α)⁻¹] using h.tsum_eq

theorem flux {lam mu α v : ℝ} (hl : 0 < lam) (hm : 0 < mu) (ha : 0 < α) (hv : 0 < v)
    {p : ℕ → ℝ} (hp : Stationary lam mu α v p) :
    removed lam α p + completed mu p = lam ∧
      removed lam α p/(removed lam α p+completed mu p) = deletionFraction lam mu α v := by
  have hd : 0 < mu+α := by positivity
  obtain ⟨hs,rfl⟩ := (stationary_iff hl.le ha.le (by positivity) hd).mp hp
  have H := busy_law (v:=v) hl.le hd hs
  let d := mu+α
  let D := d*(v+α)+mu*lam
  have hs' : 0 < d-lam := sub_pos.mpr hs
  have hw : 0 < v+lam := by positivity
  have hD : 0 < D := by dsimp [D,d]; positivity
  have dif : 1-rho lam mu α = (d-lam)/d := by unfold rho; dsimp [d]; field_simp
  have norm : Z lam mu α v = D/((v+lam)*(d-lam)) := by
    unfold Z theta
    rw [dif]
    field_simp [hs'.ne',hd.ne',hw.ne']
    dsimp [D,d]
    ring
  have hp0 : law lam mu α v 0 = α*(d-lam)/D := by
    simp only [law,theta,norm]
    field_simp [hs'.ne',hw.ne',hD.ne']
  have hb : busy (law lam mu α v) = lam*(v+lam)/D := by
    rw [H,dif,norm]
    change lam/d/((d-lam)/d)/(D/((v+lam)*(d-lam))) = _
    have hd' : d ≠ 0 := hd.ne'
    field_simp [hs'.ne',hd',hw.ne',hD.ne']
  have hall : removed lam α (law lam mu α v) + completed mu (law lam mu α v) = lam := by
    simp only [removed,completed,hp0,hb]; field_simp [hD.ne']; dsimp [D,d]; ring
  refine ⟨hall,?_⟩
  rw [hall]
  simp only [removed,hp0,hb,deletionFraction]
  change (lam*(α*(d-lam)/D)+α*(lam*(v+lam)/D))/lam = α*(d+v)/D
  field_simp [hD.ne',hl.ne']; ring
end
end AntiFlux

namespace AntiDynamics
noncomputable section
open Filter Real
open scoped Topology




def length (s : ℕ) : ℝ := (s-1 : ℕ)
def step (lam mu a v : ℝ) (f : ℕ → ℝ) (s : ℕ) : ℝ :=
  (lam*f (s+1)+mu*f (serviceMove s)+a*f (s-1)+v*f (waitMove s))/scale lam mu a v

def eval (P : (ℕ → ℝ) → ℕ → ℝ) (n : ℕ) (f : ℕ → ℝ) := (P^[n]) f
def total (P : (ℕ → ℝ) → ℕ → ℝ) (n : ℕ) (f : ℕ → ℝ) (s : ℕ) :=
  ∑ j ∈ Finset.range n, eval P j f s

def deletion (lam mu a v : ℝ) (s : ℕ) :=
  (match s with | 0 => lam | 1 => 0 | _+2 => a)/scale lam mu a v
def served (lam mu a v : ℝ) (s : ℕ) :=
  (match s with | 0 => 0 | 1 => 0 | _+2 => mu)/scale lam mu a v

def denom (lam mu a v : ℝ) := (mu+a)*(v+a)+mu*lam
def fraction (lam mu a v : ℝ) := a*(mu+a+v)/denom lam mu a v
def potential (lam mu a v : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => (lam*mu + (k:ℝ)*a*mu)/denom lam mu a v

variable {lam mu a v : ℝ}

private theorem step_const (h : scale lam mu a v ≠ 0) (c : ℝ) :
    step lam mu a v (fun _ => c) = fun _ => c := by
  funext s
  unfold step
  rw [div_eq_iff h]
  unfold scale
  ring

private theorem step_add (f g : ℕ → ℝ) :
    step lam mu a v (fun k => f k+g k) = fun k => step lam mu a v f k + step lam mu a v g k := by
  funext s; unfold step; ring

private theorem step_mul (c : ℝ) (f : ℕ → ℝ) :
    step lam mu a v (fun k => c * f k) = fun k => c * step lam mu a v f k := by
  funext s; unfold step; ring

private theorem step_le (hl : 0 ≤ lam) (hm : 0 ≤ mu) (ha : 0 ≤ a) (hv : 0 ≤ v) :
    Monotone (step lam mu a v) := by
  intro f g h s
  apply div_le_div_of_nonneg_right _ (by unfold scale; positivity)
  exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (h _) hl)
    (mul_le_mul_of_nonneg_left (h _) hm)) (mul_le_mul_of_nonneg_left (h _) ha))
    (mul_le_mul_of_nonneg_left (h _) hv)

private theorem ev_const (h : scale lam mu a v≠0) (c : ℝ) (n : ℕ) :
    eval (step lam mu a v) n (fun _ => c) = fun _ => c :=
  Function.iterate_fixed (step_const h c) n

private theorem ev_add (f g : ℕ → ℝ) (n : ℕ) :
    eval (step lam mu a v) n (fun k => f k+g k) =
      fun k => eval (step lam mu a v) n f k + eval (step lam mu a v) n g k := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [eval,Function.iterate_succ_apply'] at ih ⊢; rw [ih,step_add]

private theorem ev_mul (c : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    eval (step lam mu a v) n (fun k => c*f k) = fun k => c*eval (step lam mu a v) n f k := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [eval,Function.iterate_succ_apply'] at ih ⊢; rw [ih,step_mul]

private theorem ev_sub (f g : ℕ → ℝ) (n : ℕ) :
    eval (step lam mu a v) n (fun k => f k-g k) =
      fun k => eval (step lam mu a v) n f k - eval (step lam mu a v) n g k := by
  simpa only [neg_one_mul,sub_eq_add_neg] using (ev_add (lam:=lam) (mu:=mu) (a:=a) (v:=v) f (fun k => -1*g k) n).trans
    (congrArg (fun F : ℕ → ℝ => fun k => eval (step lam mu a v) n f k + F k) (ev_mul (-1) g n))

theorem drift (h : scale lam mu a v≠0) (hd : denom lam mu a v≠0) (s : ℕ) :
    step lam mu a v (potential lam mu a v) s - potential lam mu a v s =
      deletion lam mu a v s - fraction lam mu a v * (deletion lam mu a v s+served lam mu a v s) := by
  rcases s with _|_|s
  all_goals simp only [step,potential,deletion,served,waitMove,serviceMove,Nat.reduceSub,Nat.succ_sub_one,
    Nat.cast_succ,Nat.cast_zero,zero_mul,add_zero,sub_zero]
  all_goals unfold fraction; field_simp [h,hd]; simp only [scale,denom]; ring

theorem flow (h : scale lam mu a v≠0) (s : ℕ) :
    step lam mu a v length s-length s = lam/scale lam mu a v-(deletion lam mu a v s+served lam mu a v s) := by
  rcases s with _|_|s
  all_goals simp only [step,length,deletion,served,waitMove,serviceMove,Nat.reduceSub,Nat.succ_sub_one,
    Nat.cast_succ,Nat.cast_zero,sub_zero]
  all_goals unfold scale at *; field_simp; ring

theorem telescoping (f : ℕ → ℝ) (n s : ℕ) :
    total (step lam mu a v) n (fun k => step lam mu a v f k-f k) s =
      eval (step lam mu a v) n f s-f s := by
  unfold total
  induction n with
  | zero => simp [eval]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,ev_sub]
    simp only [eval,Function.iterate_succ_apply]
    ring

private theorem square_drift (hl : 0<lam) (hm : 0 < mu) (ha : 0<a) (hv : 0<v)
    (stable : lam ≤ mu+a) :
    step lam mu a v (fun k => (k:ℝ)^2)  ≤  fun k : ℕ => (k:ℝ)^2+3 := by
  have h : 0 < scale lam mu a v := by unfold scale; positivity
  intro s
  rcases s with _|_|s
  all_goals apply (div_le_iff₀ h).mpr; simp [waitMove,serviceMove,scale]
  all_goals first | nlinarith | nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) (sub_nonneg.mpr stable)]

theorem second_moment (hl : 0<lam) (hm : 0 < mu) (ha : 0<a) (hv : 0<v)
    (stable : lam ≤ mu+a) (n s : ℕ) :
    eval (step lam mu a v) n (fun k => (k:ℝ)^2) s  ≤  (s:ℝ)^2+3*n := by
  have h : scale lam mu a v ≠ 0 := by unfold scale; positivity
  induction n with
  | zero => simp [eval]
  | succ n ih =>
    have H := ((step_le hl.le hm.le ha.le hv.le).iterate n (square_drift hl hm ha hv stable)) s
    change eval (step lam mu a v) n (step lam mu a v (fun k => (k:ℝ)^2)) s  ≤
      eval (step lam mu a v) n (fun k : ℕ => (k:ℝ)^2+3) s at H
    rw [ev_add,ev_const h] at H
    simp only [eval,Function.iterate_succ_apply,Nat.cast_succ] at ih H ⊢
    linarith

private theorem ev_nonneg (hl : 0≤lam) (hm : 0 ≤ mu) (ha : 0≤a) (hv : 0≤v)
    (hs : scale lam mu a v ≠ 0) {f : ℕ → ℝ} (hf : ∀ k,0≤f k) (n s : ℕ) :
    0 ≤ eval (step lam mu a v) n f s := by
  have H := ((step_le hl hm ha hv).iterate n (show (fun _ => (0:ℝ))≤f from hf)) s
  change eval (step lam mu a v) n (fun _ => 0) s ≤ eval (step lam mu a v) n f s at H
  rw [ev_const hs] at H
  exact H

theorem state_jensen (hl : 0≤lam) (hm : 0 ≤ mu) (ha : 0≤a) (hv : 0≤v)
    (hs : scale lam mu a v ≠ 0) (n s : ℕ) :
    (eval (step lam mu a v) n (fun k => (k:ℝ)) s)^2 ≤
      eval (step lam mu a v) n (fun k => (k:ℝ)^2) s := by
  let P := step lam mu a v
  let m := eval P n (fun k => (k:ℝ)) s
  have hfun : (fun k : ℕ => (2*m)*(k:ℝ)) ≤ (fun k : ℕ => (k:ℝ)^2 + m^2) := by
    intro k
    nlinarith [sq_nonneg ((k:ℝ)-m)]
  have H := ((step_le hl hm ha hv).iterate n hfun) s
  change eval (step lam mu a v) n (fun k : ℕ => (2*m)*(k:ℝ)) s ≤
    eval _ n (fun k : ℕ => (k:ℝ)^2 + m^2) s at H
  rw [ev_mul,ev_add,ev_const hs] at H
  change (2*m)*m ≤ eval P n (fun k => (k:ℝ)^2) s + m^2 at H
  change m^2 ≤ _
  nlinarith only [H]

private theorem div_nat_limit (u : ℝ) : Tendsto (fun n : ℕ => u/(n:ℝ)) atTop (𝓝 0) := by
  simpa only [mul_zero,mul_one_div] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul u

theorem state_sublinear (hl : 0<lam) (hm : 0 < mu) (ha : 0<a) (hv : 0<v)
    (stable : lam ≤ mu+a) (s : ℕ) :
    Tendsto (fun n : ℕ => eval (step lam mu a v) n (fun k => (k:ℝ)) s/n) atTop (𝓝 0) := by
  let P := step lam mu a v
  let m (n : ℕ) := eval P n (fun k => (k:ℝ)) s
  have hscale : scale lam mu a v≠0 := by unfold scale; positivity
  have hpos (n : ℕ) : 0 ≤ m n := ev_nonneg hl.le hm.le ha.le hv.le hscale (fun k => Nat.cast_nonneg k) n s
  have hsq (n : ℕ) : (m n)^2 ≤ (s:ℝ)^2+3*n :=
    (state_jensen hl.le hm.le ha.le hv.le hscale n s).trans (second_moment hl hm ha hv stable n s)
  have hu : Tendsto (fun n : ℕ => ((s:ℝ)^2+3*n)/(n:ℝ)^2) atTop (𝓝 0) := by
    have H := ((div_nat_limit (s:ℝ)).pow 2).add (div_nat_limit 3)
    simp only [zero_pow (by decide : (2:ℕ)≠0),zero_add] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    field_simp
  have hms : Tendsto (fun n : ℕ => (m n/(n:ℝ))^2) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => sq_nonneg _) _ hu
    intro n; rw [div_pow]
    exact div_le_div_of_nonneg_right (hsq n) (sq_nonneg _)
  have H := Real.continuous_sqrt.continuousAt.tendsto.comp hms
  change Tendsto (fun n : ℕ => Real.sqrt ((m n/(n:ℝ))^2)) atTop (𝓝 (Real.sqrt 0)) at H
  rw [Real.sqrt_zero] at H
  exact H.congr fun n => Real.sqrt_sq (div_nonneg (hpos n) (Nat.cast_nonneg n))

theorem sublinear_test (hl : 0<lam) (hm : 0 < mu) (ha : 0<a) (hv : 0<v)
    (stable : lam ≤ mu+a) (s : ℕ) (f : ℕ→ℝ) (u w : ℝ)
    (hf : ∀ k, 0≤f k) (hub : ∀ k, f k≤u+w*k) :
    Tendsto (fun n : ℕ => eval (step lam mu a v) n f s/n) atTop (𝓝 0) := by
  have hscale : scale lam mu a v≠0 := by unfold scale; positivity
  let P := step lam mu a v
  have H := (div_nat_limit u).add ((state_sublinear hl hm ha hv stable s).const_mul w)
  simp only [mul_zero,add_zero] at H
  apply squeeze_zero (fun n => div_nonneg (ev_nonneg hl.le hm.le ha.le hv.le hscale hf n s) (Nat.cast_nonneg _)) _ H
  intro n
  have h := ((step_le hl.le hm.le ha.le hv.le).iterate n (show f≤fun k : ℕ => u+w*k from hub)) s
  change eval P n f s ≤ eval (step lam mu a v) n (fun k : ℕ => u+w*k) s at h
  rw [ev_add,ev_const hscale,ev_mul] at h
  change eval P n f s / n ≤ u/n+w*(eval P n (fun k => (k:ℝ)) s/n)
  rw [←mul_div_assoc,←add_div]
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

theorem length_sublinear (hl : 0<lam) (hm : 0 < mu) (ha : 0<a) (hv : 0<v)
    (stable : lam ≤ mu+a) (s : ℕ) :
    Tendsto (fun n : ℕ => eval (step lam mu a v) n length s/n) atTop (𝓝 0) := by
  apply sublinear_test hl hm ha hv stable s length 0 1 (fun k => Nat.cast_nonneg _)
  intro k; simp only [zero_add,one_mul,length,Nat.cast_le]
  exact Nat.sub_le ..

theorem potential_sublinear (hl : 0<lam) (hm : 0 < mu) (ha : 0<a) (hv : 0<v)
    (stable : lam ≤ mu+a) (s : ℕ) :
    Tendsto (fun n : ℕ => eval (step lam mu a v) n (potential lam mu a v) s/n) atTop (𝓝 0) := by
  have hd : 0<denom lam mu a v := by unfold denom; positivity
  apply sublinear_test hl hm ha hv stable s _ (lam*mu/denom lam mu a v) (a*mu/denom lam mu a v)
  · rintro (_|k) <;> dsimp [potential] <;> positivity
  · rintro (_|k) <;> simp only [potential,Nat.cast_zero,Nat.cast_succ,mul_zero,add_zero]
    · positivity
    · field_simp
      nlinarith only [ha]

private theorem total_sub (f g : ℕ → ℝ) (n s : ℕ) :
    total (step lam mu a v) n (fun k => f k-g k) s =
      total (step lam mu a v) n f s - total (step lam mu a v) n g s := by
  simp only [total,ev_sub,Finset.sum_sub_distrib]

private theorem total_mul (c : ℝ) (f : ℕ → ℝ) (n s : ℕ) :
    total (step lam mu a v) n (fun k => c*f k) s = c*total (step lam mu a v) n f s := by
  simp only [total,ev_mul,Finset.mul_sum]

private theorem total_const (h : scale lam mu a v≠0) (c : ℝ) (n s : ℕ) :
    total (step lam mu a v) n (fun _ => c) s = (n:ℝ)*c := by
  simp [total,ev_const h]

theorem total_flow (h : scale lam mu a v≠0) (n s : ℕ) :
    total (step lam mu a v) n (fun k => deletion lam mu a v k+served lam mu a v k) s =
      (n:ℝ)*(lam/scale lam mu a v) - (eval (step lam mu a v) n length s-length s) := by
  have H := telescoping (lam:=lam) (mu:=mu) (a:=a) (v:=v) length n s
  rw [funext (flow h),total_sub,total_const h] at H
  linarith

theorem total_deletion (h : scale lam mu a v≠0) (hd : denom lam mu a v≠0) (n s : ℕ) :
    total (step lam mu a v) n (deletion lam mu a v) s =
      fraction lam mu a v * total (step lam mu a v) n (fun k => deletion lam mu a v k+served lam mu a v k) s +
        (eval (step lam mu a v) n (potential lam mu a v) s-potential lam mu a v s) := by
  have H := telescoping (lam:=lam) (mu:=mu) (a:=a) (v:=v) (potential lam mu a v) n s
  rw [funext (drift h hd),total_sub,total_mul] at H
  linarith

theorem removal_rate (hl : 0<lam) (hm : 0 < mu) (ha : 0<a) (hv : 0<v)
    (stable : lam ≤ mu+a) (s : ℕ) :
    Tendsto (fun n : ℕ => total (step lam mu a v) n (fun k => deletion lam mu a v k+served lam mu a v k) s/n)
      atTop (𝓝 (lam/scale lam mu a v)) := by
  have hscale : scale lam mu a v≠0 := by unfold scale; positivity
  have H := (tendsto_const_nhds (x:=lam/scale lam mu a v)).sub
    ((length_sublinear hl hm ha hv stable s).sub (div_nat_limit (length s)))
  simp only [sub_zero] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [total_flow hscale]
  field_simp

theorem finite_start_fraction (hl : 0<lam) (hm : 0 < mu) (ha : 0<a) (hv : 0<v)
    (stable : lam ≤ mu+a) (s : ℕ) :
    Tendsto (fun n : ℕ => total (step lam mu a v) n (deletion lam mu a v) s /
      total (step lam mu a v) n (fun k => deletion lam mu a v k+served lam mu a v k) s)
      atTop (𝓝 (fraction lam mu a v)) := by
  have hscale : 0<scale lam mu a v := by unfold scale; positivity
  have hd : 0<denom lam mu a v := by unfold denom; positivity
  have hp := (potential_sublinear hl hm ha hv stable s).sub (div_nat_limit (potential lam mu a v s))
  have hR := removal_rate hl hm ha hv stable s
  have hD := (hR.const_mul (fraction lam mu a v)).add hp
  simp only [sub_zero,add_zero] at hD
  have hDel : Tendsto (fun n : ℕ => total (step lam mu a v) n (deletion lam mu a v) s/n)
      atTop (𝓝 (fraction lam mu a v*(lam/scale lam mu a v))) := by
    apply hD.congr
    intro n
    rw [total_deletion hscale.ne' hd.ne']
    ring
  have H := hDel.div hR (div_pos hl hscale).ne'
  rw [mul_div_cancel_right₀ _ (div_pos hl hscale).ne'] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hn.ne') _ _


end
end AntiDynamics

namespace AntiOverload
open AntiDynamics Filter Real MeasureTheory
open scoped Topology ENNReal
noncomputable section

def tilt (lam mu a : ℝ) := (1+(mu+a)/lam)/2
def coeff (lam mu a v t : ℝ) := (lam*t+(mu+a)/t+v)/scale lam mu a v
def low (s : ℕ) : ℝ := if s≤1 then 1 else 0

variable {lam mu a v : ℝ}

private theorem params (hl : 0<lam) (hm : 0 < mu) (ha : 0<a) (hv : 0<v)
    (hover : mu+a<lam) :
    let t := tilt lam mu a
    let c := coeff lam mu a v t
    0<t ∧ t<1 ∧ 0<c ∧ c<1 := by
  let t := tilt lam mu a
  have hd : 0 < mu+a := add_pos hm ha
  have hu : (mu+a)/lam < 1 := (div_lt_one hl).mpr hover
  have ht : 0<t := by dsimp [t,tilt]; positivity
  have ht' : t<1 := by dsimp [t,tilt]; linarith
  have ht2 : mu+a<lam*t := by
    dsimp [t,tilt]; field_simp; linarith
  have hS : 0 < scale lam mu a v := by unfold scale; positivity
  refine ⟨ht,ht',div_pos (by positivity) hS,?_⟩
  apply (div_lt_one hS).mpr
  change lam*t+(mu+a)/t+v<lam+mu+a+v
  field_simp; nlinarith only [mul_pos (sub_pos.mpr ht') (sub_pos.mpr ht2)]

private theorem kick (hl : 0<lam) (hm : 0 < mu) (ha : 0<a) (hv : 0<v)
    {t : ℝ} (ht : 0<t) (ht' : t<1) (s : ℕ) :
    step lam mu a v (fun k => t^k) s ≤ coeff lam mu a v t * t^s := by
  have hS : 0 < scale lam mu a v := by unfold scale; positivity
  rcases s with _|_|s
  all_goals simp only [step,coeff,serviceMove,waitMove,Nat.succ_sub_one,Nat.reduceSub,pow_succ,
    pow_zero,one_mul,mul_one,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hS]
  · field_simp
    nlinarith only [mul_pos (sub_pos.mpr ht') (show 0 < mu+a+v*t by positivity)]
  · field_simp
    nlinarith only [mul_pos (sub_pos.mpr ht') hm]
  · field_simp
    ring_nf
    exact le_rfl

private theorem operator_mono (hl : 0<lam) (hm : 0 < mu) (ha : 0<a) (hv : 0<v) :
    Monotone (step lam mu a v) := by
  intro f g h s
  unfold step
  apply div_le_div_of_nonneg_right _ (by unfold scale; positivity)
  exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (h _) hl.le)
    (mul_le_mul_of_nonneg_left (h _) hm.le)) (mul_le_mul_of_nonneg_left (h _) ha.le))
    (mul_le_mul_of_nonneg_left (h _) hv.le)

private theorem affine (hs : scale lam mu a v≠0) (f : ℕ→ℝ) (d h : ℝ) (s : ℕ) :
    step lam mu a v (fun k => d+h*f k) s = d+h*step lam mu a v f s := by
  unfold step
  field_simp [hs]
  unfold scale
  ring

private theorem envelope (hl : 0<lam) (hm : 0 < mu) (ha : 0<a) (hv : 0<v)
    {t B : ℝ} (ht : 0<t) (ht' : t<1) (hB : 0≤B) (f : ℕ→ℝ) (d : ℝ)
    (hf : ∀ s, |f s-d|≤B*t^s) (n s : ℕ) :
    |eval (step lam mu a v) n f s-d| ≤ (B*(coeff lam mu a v t)^n)*t^s := by
  let c := coeff lam mu a v t
  let P := step lam mu a v
  have hc : 0≤c := by dsimp [c,coeff,scale]; positivity
  have hS : scale lam mu a v≠0 := by unfold scale; positivity
  induction n generalizing s with
  | zero => simpa [eval] using hf s
  | succ n ih =>
    let L := B*c^n
    have hL : 0≤L := mul_nonneg hB (pow_nonneg hc _)
    have hi : eval P n f ≤ fun k => d+L*t^k := fun k => by
      have h := (abs_le.mp (ih k)).2
      change eval P n f k-d≤L*t^k at h
      linarith
    have lo : (fun k => d+(-L)*t^k) ≤ eval P n f := fun k => by
      have h := (abs_le.mp (ih k)).1
      change -(L*t^k)≤eval P n f k-d at h
      linarith
    have H := operator_mono hl hm ha hv hi s
    have G := operator_mono hl hm ha hv lo s
    rw [affine hS (fun k => t^k) d L] at H
    rw [affine hS (fun k => t^k) d (-L)] at G
    have kbound := mul_le_mul_of_nonneg_left (kick hl hm ha hv ht ht' s) hL
    change L*P (fun k => t^k) s ≤ L*(c*t^s) at kbound
    change P (eval P n f) s ≤ d+L*P (fun k => t^k) s at H
    change d+(-L)*P (fun k => t^k) s ≤ P (eval P n f) s at G
    simp only [eval,Function.iterate_succ_apply',pow_succ]
    rw [←mul_assoc B]
    change |P (eval P n f) s-d| ≤ (L*c)*t^s
    rw [abs_le]; constructor <;> nlinarith only [H,G,kbound]

theorem low_bound (hl : 0<lam) (hm : 0 < mu) (ha : 0<a) (hv : 0<v) (hover : mu+a<lam)
    (n s : ℕ) :
    let t := tilt lam mu a
    0≤eval (step lam mu a v) n low s ∧
      eval (step lam mu a v) n low s ≤ ((1/t)*t^s) * (coeff lam mu a v t)^n := by
  let t := tilt lam mu a
  obtain ⟨ht,ht',_,_⟩ := params hl hm ha hv hover
  have H := envelope hl hm ha hv ht ht' (one_div_nonneg.mpr ht.le) low 0 (fun k => ?_) n s
  · have h₀ := (operator_mono hl hm ha hv).iterate n (show (fun _ => (0:ℝ)) ≤ low from fun k => by unfold low; split <;> norm_num)
    have hfix : step lam mu a v (fun _=>0) = fun _=>0 := by funext k; simp [step]
    have hzero := Function.iterate_fixed hfix n
    rw [hzero] at h₀
    have hnon : 0 ≤ eval (step lam mu a v) n low s := h₀ s
    refine ⟨hnon,?_⟩
    rw [sub_zero,abs_of_nonneg hnon] at H
    linarith only [H,show (1/t)*(coeff lam mu a v t)^n*t^s=((1/t)*t^s)*(coeff lam mu a v t)^n by ring]
  · rcases k with _|_|k
    · simpa [low] using (one_le_div₀ ht).mpr (by linarith : t≤1)
    · simp [low,ht.ne']
    · simp [low,show ¬k+2≤1 by omega]
      positivity

theorem low_summable (hl : 0<lam) (hm : 0 < mu) (ha : 0<a) (hv : 0<v) (hover : mu+a<lam)
    (s : ℕ) :
    Summable (fun n : ℕ => eval (step lam mu a v) n low s) := by
  obtain ⟨_,_,hc,hc'⟩ := params hl hm ha hv hover
  have hg := (hasSum_geometric_of_lt_one hc.le hc').summable.mul_left
    ((1/tilt lam mu a)*tilt lam mu a^s)
  exact Summable.of_nonneg_of_le (fun n => (low_bound hl hm ha hv hover n s).1)
    (fun n => (low_bound hl hm ha hv hover n s).2) hg

theorem low_visits (hl : 0<lam) (hm : 0 < mu) (ha : 0<a) (hv : 0<v) (hover : mu+a<lam)
    (s : ℕ) :
    let t := tilt lam mu a
    (∑' n : ℕ, eval (step lam mu a v) n low s) ≤ ((1/t)*t^s)/(1-coeff lam mu a v t) := by
  obtain ⟨_,_,hc,hc'⟩ := params hl hm ha hv hover
  have hg := (hasSum_geometric_of_lt_one hc.le hc').mul_left ((1/tilt lam mu a)*tilt lam mu a^s)
  calc
    _ ≤ ∑' n : ℕ, ((1/tilt lam mu a)*tilt lam mu a^s)*(coeff lam mu a v (tilt lam mu a))^n :=
      (low_summable hl hm ha hv hover s).tsum_le_tsum (fun n => (low_bound hl hm ha hv hover n s).2) hg.summable
    _ = _ := hg.tsum_eq.trans (div_eq_mul_inv ..).symm

theorem ae_eventually_busy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ→Ω→ℕ) (hl : 0<lam) (hm : 0 < mu) (ha : 0<a) (hv : 0<v) (hover : mu+a<lam) (s : ℕ)
    (hlaw : ∀ n, μ {ω | X n ω≤1}=ENNReal.ofReal (eval (step lam mu a v) n low s)) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, 2≤X n ω := by
  have hs := low_summable hl hm ha hv hover s
  have hsum : (∑' n : ℕ, μ {ω | X n ω≤1}) ≠ ⊤ := by
    simp_rw [hlaw]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (low_bound hl hm ha hv hover n s).1) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω] with n hn
  change ¬ X n ω ≤ 1 at hn
  omega

private theorem reward_limit (hl : 0<lam) (hm : 0 < mu) (ha : 0<a) (hv : 0<v)
    (hover : mu+a<lam) (s : ℕ) (f : ℕ→ℝ) (d : ℝ) (hf : ∀ k, f (k+2)=d) :
    Tendsto (fun n => eval (step lam mu a v) n f s) atTop (𝓝 d) := by
  let t := tilt lam mu a
  let c := coeff lam mu a v t
  obtain ⟨ht,ht',hc,hc'⟩ := params hl hm ha hv hover
  let U := |f 0-d|+|f 1-d|
  have hU : 0≤U := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have henv := envelope hl hm ha hv ht ht' (div_nonneg hU ht.le) f d (fun k => ?_)
  · have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one hc.le hc').const_mul (U/t)).mul_const (t^s)
    simp only [mul_zero,zero_mul] at hlim
    have h := squeeze_zero (fun _ => abs_nonneg _) (fun n => henv n s) hlim
    exact (tendsto_iff_norm_sub_tendsto_zero).mpr h
  · rcases k with _|_|k
    · rw [pow_zero,mul_one,le_div_iff₀ ht]
      exact (mul_le_of_le_one_right (abs_nonneg _) ht'.le).trans (le_add_of_nonneg_right (abs_nonneg _))
    · change |f 1-d| ≤ (U/t)*t^1
      rw [pow_one,div_mul_cancel₀ _ ht.ne']
      exact le_add_of_nonneg_left (abs_nonneg _)
    · simp only [hf,sub_self,abs_zero]
      positivity

theorem finite_start_fraction (hl : 0<lam) (hm : 0 < mu) (ha : 0<a) (hv : 0<v)
    (hover : mu+a<lam) (s : ℕ) :
    Tendsto (fun n : ℕ => total (step lam mu a v) n (deletion lam mu a v) s /
      total (step lam mu a v) n (fun k => deletion lam mu a v k+served lam mu a v k) s)
      atTop (𝓝 (a/(mu+a))) := by
  let P := step lam mu a v
  let S := scale lam mu a v
  have hS : 0<S := by dsimp [S,scale]; positivity
  have hd := (reward_limit hl hm ha hv hover s (deletion lam mu a v) (a/S) (fun _ => rfl)).cesaro
  have hr := (reward_limit hl hm ha hv hover s (fun k => deletion lam mu a v k+served lam mu a v k)
    ((mu+a)/S) (fun k => by change a/S+mu/S=(mu+a)/S; ring)).cesaro
  have H := hd.div hr (div_pos (add_pos hm ha) hS).ne'
  rw [div_div_div_cancel_right₀ hS.ne'] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  change (n:ℝ)⁻¹*total P n _ s / ((n:ℝ)⁻¹*total P n _ s) = _
  exact mul_div_mul_left _ _ (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne'))

end
end AntiOverload

namespace AntiPath
open Finset Filter Real AntiDynamics
open scoped Topology
noncomputable section



structure Valid (r : Rates) : Prop where
  lam : 0<r.lam
  mu : 0<r.mu
  a : 0<r.a
  v : 0<r.v
  stable : r.lam≤r.mu+r.a



open Event















private def one (r : Rates) (f : Event → ℝ) : ℝ := ∑ e, probability r e*f e

variable {r : Rates}
private theorem scale_pos (h : Valid r) : 0<scale r.lam r.mu r.a r.v := by
  unfold scale; linarith [h.lam,h.mu,h.a,h.v]
private theorem denom_pos (h : Valid r) : 0<denom r.lam r.mu r.a r.v := by
  unfold denom; have := h.lam; have := h.mu; have := h.a; have := h.v; positivity
theorem pnonneg (h : Valid r) (e : Event) : 0≤probability r e := by
  cases e <;> apply div_nonneg _ (scale_pos h).le <;> first | exact h.lam.le | exact h.mu.le | exact h.a.le | exact h.v.le
private theorem sumE (f : Event → ℝ) : (∑ e,f e)=f arrival+f service+f anti+f leave := by
  rw [show (univ : Finset Event)={arrival,service,anti,leave} by decide]
  simp [add_assoc]
theorem normalized (h : Valid r) : ∑ e,probability r e=1 := by
  rw [sumE]; simp only [probability,←add_div]; exact div_self (scale_pos h).ne'
private theorem weighted_mono (h : Valid r) {N} {f g : Word N → ℝ} (H : ∀ w,f w≤g w) :
    expectation r N f≤expectation r N g :=
  sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left (H w) (prod_nonneg (fun _ _ => pnonneg h _)))

theorem total_weight (h : Valid r) (N : ℕ) : ∑ w : Word N,weight r w=1 := by
  have H := Fintype.prod_sum (fun (_ : Fin N) (e : Event) => probability r e)
  change (∑ w : Fin N → Event, ∏ j,probability r (w j)) = 1
  simpa only [normalized h,prod_const_one] using H.symm
private theorem expect_const (h : Valid r) (N : ℕ) (c : ℝ) : expectation r N (fun _ => c)=c := by
  simp [expectation,←sum_mul,total_weight h]
private theorem expect_add {N} (f g : Word N → ℝ) :
    expectation r N (fun w => f w+g w) = expectation r N f+expectation r N g := by
  simp [expectation,mul_add,sum_add_distrib]
private theorem expect_mul {N} (c : ℝ) (f : Word N → ℝ) :
    expectation r N (fun w => c*f w) = c*expectation r N f := by
  simp only [expectation,mul_left_comm (weight r _) c,←mul_sum]
private theorem split_expect {N} (f : Word (N+1) → ℝ) :
    expectation r (N+1) f = one r (fun e => expectation r N (fun w => f (Fin.cons e w))) := by
  let E := Fin.consEquiv (fun _ : Fin (N+1) => Event)
  unfold expectation one
  rw [← E.sum_comp (fun w => weight r w*f w),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro e _
  rw [mul_sum]
  apply sum_congr rfl
  intro w _
  change weight r (Fin.cons e w)*f (Fin.cons e w) = _
  rw [weight,Fin.prod_univ_succ]
  simp [weight,mul_assoc]

private theorem step_one (s) (f : ℕ → ℝ) :
    one r (fun e => f (move s e)) = step r.lam r.mu r.a r.v f s := by
  rw [one,sumE]; simp only [probability,move,step]; ring
theorem terminal_mean_unconditional (r : Rates) (N s : ℕ) (f : ℕ → ℝ) :
    expectation r N (fun w => f (endpoint N s w)) = eval (step r.lam r.mu r.a r.v) N f s := by
  induction N generalizing s with
  | zero => simp [expectation,weight,endpoint,eval]
  | succ N ih =>
    rw [split_expect]
    simp only [endpoint,Fin.cons_zero,Fin.tail_cons,ih,step_one,eval,Function.iterate_succ_apply']

theorem terminal_mean (_h : Valid r) (N s : ℕ) (f : ℕ → ℝ) :
    expectation r N (fun w => f (endpoint N s w)) = eval (step r.lam r.mu r.a r.v) N f s :=
  terminal_mean_unconditional r N s f

private theorem sum_shift (h : Valid r) {N : ℕ} (b : ℝ) (f : Word N → ℝ) :
    expectation r N (fun w => b+f w) = b+expectation r N f := by rw [expect_add,expect_const h]
private theorem sq_shift (h : Valid r) {N : ℕ} (b : ℝ) (f : Word N → ℝ) :
    expectation r N (fun w => (b+f w)^2) = b^2+2*b*expectation r N f+expectation r N (fun w => (f w)^2) := by
  have he (w) : (b+f w)^2 = b^2+2*b*f w+(f w)^2 := by ring
  simp only [he,expect_add,expect_const h,expect_mul]

private theorem zero_score (h : Valid r) (c : ℕ → Event → ℝ) (hc : ∀ s, one r (c s)=0) (N s : ℕ) :
    expectation r N (count c N s)=0 := by
  induction N generalizing s with
  | zero => exact expect_const h _ _
  | succ N ih =>
    rw [split_expect]
    simpa only [count,Fin.cons_zero,Fin.tail_cons,sum_shift h,ih,add_zero] using hc s

private theorem variance (h : Valid r) (c : ℕ → Event → ℝ) (hc : ∀ s, one r (c s)=0)
    (hb : ∀ s e, |c s e|≤2) (N s : ℕ) :
    expectation r N (fun w => (count c N s w)^2) ≤ 4*N := by
  induction N generalizing s with
  | zero => simp [count,expect_const h]
  | succ N ih =>
    rw [split_expect]
    simp only [count,Fin.cons_zero,Fin.tail_cons,sq_shift h,zero_score h c hc,mul_zero,add_zero]
    calc
      _ ≤ ∑ e, probability r e * (4+4*N) := by
        apply sum_le_sum
        intro e _
        apply mul_le_mul_of_nonneg_left _ (pnonneg h e)
        apply add_le_add _ (ih _)
        have hh := (abs_le.mp (hb s e))
        nlinarith [mul_nonneg (sub_nonneg.mpr hh.2) (show 0≤2+c s e by linarith [hh.1])]
      _ = _ := by rw [←sum_mul,normalized h,Nat.cast_succ]; ring

private theorem correct (h : Valid r) (cost : ℕ → Event → ℝ) (φ : ℕ → ℝ)
    (hd : ∀ s, one r (cost s) = step r.lam r.mu r.a r.v φ s-φ s)
    (hb : ∀ s e, |cost s e|≤1) (hφ : ∀ s e, |φ (move s e)-φ s|≤1)
    (hs : ∀ s, |φ s|≤(s:ℝ)) (N s : ℕ) :
    expectation r N (fun w => (count cost N s w)^2) ≤ 21*N+6*(s:ℝ)^2 := by
  let c := fun s e => cost s e-(φ (move s e)-φ s)
  have hc (s) : one r (c s)=0 := by
    have hh := hd s
    rw [←step_one] at hh
    simp only [one,c,mul_sub,sum_sub_distrib,←sum_mul,normalized h,one_mul] at hh ⊢
    linarith
  have hb' (s e) : |c s e|≤2 := (abs_sub _ _).trans (by linarith [hb s e,hφ s e])
  have he (N s) (w : Word N) : count cost N s w = count c N s w+φ (endpoint N s w)-φ s := by
    induction N generalizing s with
    | zero => simp [count,endpoint]
    | succ N ih => simp only [count,endpoint,ih]; dsimp [c]; ring
  have pointwise (w : Word N) : (count cost N s w)^2 ≤
      3*(count c N s w)^2 + 3*(endpoint N s w:ℝ)^2 + 3*(s:ℝ)^2 := by
    rw [he]
    have h1 := (sq_le_sq₀ (abs_nonneg _) (Nat.cast_nonneg _)).mpr (hs (endpoint N s w))
    have h2 := (sq_le_sq₀ (abs_nonneg _) (Nat.cast_nonneg _)).mpr (hs s)
    rw [sq_abs] at h1 h2
    nlinarith [sq_nonneg (count c N s w-φ (endpoint N s w)),
      sq_nonneg (count c N s w+φ s),sq_nonneg (φ (endpoint N s w)+φ s)]
  have H := weighted_mono h pointwise
  simp only [expect_add,expect_mul,expect_const h] at H
  have ht := terminal_mean h N s (fun k => (k:ℝ)^2)
  rw [ht] at H
  linarith [variance h c hc hb' N s,second_moment h.lam h.mu h.a h.v h.stable N s]

private theorem near (s : ℕ) (e : Event) : move s e=s ∨ move s e=s+1 ∨ s=move s e+1 := by
  rcases s with _|_|s <;> cases e <;> simp [move,waitMove,serviceMove]
private theorem lip_of_succ (φ : ℕ → ℝ) (h : ∀ s, |φ (s+1)-φ s|≤1) (s e) : |φ (move s e)-φ s|≤1 := by
  rcases near s e with he|he|he
  · rw [he]; norm_num
  · rw [he]; exact h _
  · rw [abs_sub_comm]; nth_rw 1 [he]; exact h _
private theorem bound_of_succ (φ : ℕ → ℝ) (h0 : φ 0=0) (h : ∀ s, |φ (s+1)-φ s|≤1) (s) : |φ s|≤(s:ℝ) := by
  induction s with
  | zero => simp [h0]
  | succ s ih =>
    have hh := abs_add_le (φ (s+1)-φ s) (φ s)
    rw [sub_add_cancel] at hh
    push_cast
    linarith [h s]

private abbrev V (r : Rates) := potential r.lam r.mu r.a r.v
abbrev q (r : Rates) := fraction r.lam r.mu r.a r.v
abbrev arrivalRate (r : Rates) := r.lam/scale r.lam r.mu r.a r.v

private theorem pot_succ (h : Valid r) (s : ℕ) : |V r (s+1)-V r s|≤1 := by
  have D := denom_pos h
  have H1 : r.lam*r.mu≤denom r.lam r.mu r.a r.v := by
    unfold denom; nlinarith [mul_pos (add_pos h.mu h.a) (add_pos h.v h.a)]
  have H2 : r.a*r.mu≤denom r.lam r.mu r.a r.v := by
    unfold denom; nlinarith [mul_pos h.mu h.v,mul_pos h.a h.v,sq_nonneg r.a,mul_pos h.mu h.lam]
  cases s with
  | zero =>
    simp only [V,potential,Nat.cast_zero,zero_mul,add_zero,sub_zero]
    rw [abs_of_nonneg (div_nonneg (mul_nonneg h.lam.le h.mu.le) D.le),div_le_one D]
    exact H1
  | succ n =>
    simp only [V,potential,Nat.cast_succ,←sub_div]
    rw [show (r.lam*r.mu+((n:ℝ)+1)*r.a*r.mu)-(r.lam*r.mu+n*r.a*r.mu)=r.a*r.mu by ring,
      abs_of_nonneg (div_nonneg (mul_nonneg h.a.le h.mu.le) D.le),div_le_one D]
    exact H2

private theorem req (h : Valid r) : 0≤q r ∧ q r≤1 := by
  have hd := denom_pos h
  unfold q fraction
  constructor
  · exact div_nonneg (mul_nonneg h.a.le ((add_pos (add_pos h.mu h.a) h.v).le)) hd.le
  · rw [div_le_one hd]; unfold denom; nlinarith [mul_pos h.mu h.v,mul_pos h.mu h.lam]

private theorem rarr (h : Valid r) : 0<arrivalRate r ∧ arrivalRate r≤1 := by
  refine ⟨div_pos h.lam (scale_pos h), (div_le_one (scale_pos h)).mpr ?_⟩
  unfold scale; linarith [h.mu,h.a,h.v]

private theorem one_del (s : ℕ) : one r (deleted s)=deletion r.lam r.mu r.a r.v s := by
  rcases s with _|_|s <;> simp [one,sumE,probability,deleted,deletion]
private theorem one_rem (s : ℕ) : one r (removed s)=deletion r.lam r.mu r.a r.v s+served r.lam r.mu r.a r.v s := by
  rcases s with _|_|s <;> simp +arith [one,sumE,probability,removed,deleted,deletion,served,add_comm]

theorem marks (s : ℕ) (e : Event) :
    0≤deleted s e ∧ deleted s e≤1 ∧ 0≤removed s e ∧ removed s e≤1 := by
  rcases s with _|_|s <;> cases e <;> simp +arith [deleted,removed]

/-- The squared error between deletions and the predicted fraction of all removals grows at most linearly. -/
theorem deleted_mse (h : Valid r) (N s : ℕ) :
    expectation r N (fun w => (deletions N s w-q r*removals N s w)^2) ≤ 21*N+6*(s:ℝ)^2 := by
  let cost := fun s e => deleted s e-q r*removed s e
  have he (N s) (w : Word N) : count cost N s w = deletions N s w-q r*removals N s w := by
    induction N generalizing s with
    | zero => simp [deletions,removals,count]
    | succ N ih => simp only [deletions,removals,count,ih,cost]; ring
  simp_rw [←he]
  apply correct h cost (V r)
  · intro s
    rw [drift (scale_pos h).ne' (denom_pos h).ne',←one_rem,←one_del]
    simp only [cost,one,mul_sub,sum_sub_distrib,mul_left_comm (probability r _) (q r),←mul_sum,q]
  · intro s e
    obtain ⟨hq,hq1⟩ := req h
    obtain ⟨hd,hd1,hr,hr1⟩ := marks s e
    have hqp : 0≤q r*removed s e := mul_nonneg hq hr
    have hqp1 : q r*removed s e≤1 := mul_le_one₀ hq1 hr hr1
    exact abs_le.mpr ⟨by dsimp [cost]; linarith,by dsimp [cost]; linarith⟩
  · exact lip_of_succ _ (pot_succ h)
  · exact bound_of_succ _ rfl (pot_succ h)

private theorem len_succ (s : ℕ) : |(-length (s+1))-(-length s)|≤1 := by
  rcases s with _|s <;> simp [length]

/-- The squared error between total removals and normalized arrival throughput grows at most linearly. -/
theorem removal_mse (h : Valid r) (N s : ℕ) :
    expectation r N (fun w => (removals N s w-(N:ℝ)*arrivalRate r)^2) ≤ 21*N+6*(s:ℝ)^2 := by
  let cost := fun s e => removed s e-arrivalRate r
  have he (N s) (w : Word N) : count cost N s w = removals N s w-(N:ℝ)*arrivalRate r := by
    induction N generalizing s with
    | zero => simp [removals,count]
    | succ N ih => simp only [removals,count,ih,cost,Nat.cast_succ]; ring
  simp_rw [←he]
  apply correct h cost (fun s => -length s)
  · intro s
    have hf := flow (scale_pos h).ne' s
    rw [←one_rem] at hf
    simp only [cost,one,mul_sub,sum_sub_distrib,←sum_mul,normalized h,one_mul]
    change _ = step r.lam r.mu r.a r.v (fun s => -length s) s - -length s
    have hs : step r.lam r.mu r.a r.v (fun s => -length s) s = -step r.lam r.mu r.a r.v length s := by unfold step; ring
    rw [hs]
    change one r (removed s) - arrivalRate r = _
    linarith only [hf]
  · intro s e
    obtain ⟨hp,hp1⟩ := rarr h
    obtain ⟨_,_,hr,hr1⟩ := marks s e
    exact abs_le.mpr ⟨by dsimp [cost]; linarith,by dsimp [cost]; linarith⟩
  · exact lip_of_succ (fun s => -length s) len_succ
  · exact bound_of_succ (fun s => -length s) (by simp [length]) len_succ

/-- Appending one event changes a realized count by that event's single reward. -/
theorem count_snoc (cost : ℕ → Event → ℝ) (N s : ℕ) (w : Word N) (e : Event) :
    count cost (N+1) s (Fin.snoc w e) = count cost N s w + cost (endpoint N s w) e := by
  induction N generalizing s with
  | zero => simp [count,endpoint,Fin.snoc_zero]
  | succ N ih =>
    obtain ⟨⟨b,w⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (N+1) => Event)).surjective w
    change count cost (N+2) s (Fin.snoc (Fin.cons b w) e) =
      count cost (N+1) s (Fin.cons b w)+cost (endpoint (N+1) s (Fin.cons b w)) e
    rw [←Fin.cons_snoc_eq_snoc_cons]
    simp [count,endpoint,add_assoc]
    exact ih _ _

private theorem tail {r : Rates} (h : Valid r) (s : ℕ) (f : (N : ℕ) → Word N → ℝ)
    (hb : ∀ N, expectation r N (fun w => (f N w)^2) ≤ 21*N+6*(s:ℝ)^2) {c : ℝ} (hc : 0<c) :
    Tendsto (fun N => expectation r N (fun w => if c*(N:ℝ) ≤ |f N w| then (1:ℝ) else 0)) atTop (𝓝 0) := by
  have hz := tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)
  have ht : Tendsto (fun N : ℕ => (21*(N:ℝ)+6*(s:ℝ)^2)/(c*(N:ℝ))^2) atTop (𝓝 0) := by
    have hx := (hz.const_mul (21/c^2)).add ((hz.pow 2).const_mul (6*(s:ℝ)^2/c^2))
    simp only [zero_pow (by decide : 2≠0),mul_zero,add_zero] at hx
    apply hx.congr'
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hn : (N:ℝ)≠0 := by exact_mod_cast (show N≠0 by omega)
    field_simp
  apply squeeze_zero' _ _ ht
  · filter_upwards with N
    apply sum_nonneg
    intro w _
    apply mul_nonneg (prod_nonneg (fun _ _ => pnonneg h _))
    dsimp only
    split_ifs <;> norm_num
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
    have hm (w : Word N) : (if c*(N:ℝ) ≤ |f N w| then (1:ℝ) else 0) ≤
        (1/(c*(N:ℝ))^2)*(f N w)^2 := by
      split_ifs with hw
      · have hh := (sq_le_sq₀ (mul_pos hc hn).le (abs_nonneg _)).mpr hw
        rw [sq_abs] at hh
        rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),one_mul]
        exact hh
      · positivity
    have H := weighted_mono h hm
    rw [expect_mul,one_div] at H
    rw [div_eq_inv_mul]
    exact H.trans (mul_le_mul_of_nonneg_left (hb N) (by positivity : 0≤((c*(N:ℝ))^2)⁻¹))

/-- Probability that the observed deletion fraction misses the target by at least ε tends to zero. -/
theorem convergence (r : Rates) (h : Valid r) (s : ℕ) {ε : ℝ} (hε : 0<ε) :
    Tendsto (fun N => expectation r N (fun w =>
      if ε ≤ |deletions N s w / removals N s w - q r| then (1:ℝ) else 0)) atTop (𝓝 0) := by
  let u := arrivalRate r
  have hu : 0<u := (rarr h).1
  let F := fun N (w : Word N) => deletions N s w - q r*removals N s w
  let G := fun N (w : Word N) => removals N s w - (N:ℝ)*u
  have hF := tail h s F (fun N => deleted_mse h N s) (by positivity : 0<ε*u/2)
  have hG := tail h s G (fun N => removal_mse h N s) (by positivity : 0<u/2)
  have H := hF.add hG
  rw [zero_add] at H
  apply squeeze_zero' _ _ H
  · filter_upwards with N
    apply sum_nonneg
    intro w _
    apply mul_nonneg (prod_nonneg (fun _ _ => pnonneg h _))
    dsimp only
    split_ifs <;> norm_num
  · filter_upwards [eventually_ge_atTop 1] with N hN
    rw [←expect_add]
    apply weighted_mono h
    intro w
    by_cases hf : ε*u/2*(N:ℝ)≤|F N w|
    · simp only [if_pos hf]; split_ifs <;> norm_num
    by_cases hg : u/2*(N:ℝ)≤|G N w|
    · simp only [if_pos hg]; split_ifs <;> norm_num
    simp only [if_neg hf,if_neg hg,add_zero]
    have hsmall := abs_lt.mp (lt_of_not_ge hg)
    have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
    have hr : u/2*N < removals N s w := by dsimp [G] at hsmall; linarith [hsmall.1]
    have hr0 : 0<removals N s w := (by positivity : 0<u/2*N).trans hr
    have hform : deletions N s w/removals N s w-q r=F N w/removals N s w := by
      dsimp [F]; field_simp
    rw [hform,abs_div,abs_of_pos hr0]
    have hfinal : |F N w|/removals N s w < ε := by
      apply (div_lt_iff₀ hr0).mpr
      linarith [mul_lt_mul_of_pos_left hr hε,lt_of_not_ge hf]
    simp [if_neg hfinal.not_ge]

end
end AntiPath

namespace AntiStrong

open Filter MeasureTheory
open scoped Topology NNReal ENNReal


private theorem positive_summable_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (F : ℕ → Ω → ℝ) (hf : ∀ n, Integrable (F n) P) (hpos : ∀ n x, 0 ≤ F n x)
    (hs : Summable fun n => ∫ x, F n x ∂P) : ∀ᵐ x ∂P, Summable fun n => F n x := by
  have hm n : AEMeasurable (fun x => ENNReal.ofReal (F n x)) P :=
    (hf n).aemeasurable.ennreal_ofReal
  have hfinite : (∫⁻ x, ∑' n, ENNReal.ofReal (F n x) ∂P) ≠ ⊤ := by
    rw [lintegral_tsum hm]
    have hi n := ofReal_integral_eq_lintegral_ofReal (hf n) (ae_of_all _ (hpos n))
    simp_rw [← hi]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (hpos n)) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hfinite] with x hx
  let f : ℕ → ℝ≥0 := fun n => ⟨F n x,hpos n x⟩
  have hcoe : ∀ n, (f n : ℝ≥0∞) = ENNReal.ofReal (F n x) := fun n => ENNReal.ofReal_coe_nnreal.symm
  have hsum : (∑' n, (f n : ℝ≥0∞)) ≠ ⊤ := by simpa only [hcoe] using hx.ne
  exact ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hsum

/-- At square indices the integrated squared relative errors form a convergent series. -/
theorem square_subsequence {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : ℕ → Ω → ℝ) {r C : ℝ} (hc : 0 ≤ C)
    (hi : ∀ n, Integrable (fun x => (X n x - n*r)^2) P)
    (hb : ∀ n, (∫ x, (X n x - n*r)^2 ∂P) ≤ C*(n+1)) :
    ∀ᵐ x ∂P, Tendsto (fun k : ℕ => (X (k^2) x - (k:ℝ)^2*r)/(k:ℝ)^2) atTop (𝓝 0) := by
  let F (k : ℕ) (x : Ω) := (X (k^2) x - ((k^2 : ℕ):ℝ)*r)^2 / ((k:ℝ)^2)^2
  have hf k : Integrable (F k) P := (hi (k^2)).div_const (((k:ℝ)^2)^2)
  have hpos k x : 0 ≤ F k x := by dsimp [F]; positivity
  have he k : (∫ x, F k x ∂P) ≤ C*2*(1/(k:ℝ)^2) := by
    by_cases hz : k=0
    · subst k; simp [F]
    have hk : (1:ℝ)≤k := by exact_mod_cast (show 1≤k by omega)
    have hsq : 0 < (k:ℝ)^2 := by positivity
    have hbound := hb (k^2)
    simp only [Nat.cast_pow] at hbound
    simp only [F,integral_div,Nat.cast_pow]
    rw [div_le_iff₀ (sq_pos_of_pos hsq)]
    calc
      _ ≤ C*((k:ℝ)^2+1) := hbound
      _ ≤ C*((k:ℝ)^2+(k:ℝ)^2) := by gcongr; nlinarith
      _ = _ := by field_simp; ring
  have hsum : Summable (fun k => ∫ x, F k x ∂P) :=
    Summable.of_nonneg_of_le (fun k => integral_nonneg (hpos k)) he
      ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (C*2))
  filter_upwards [positive_summable_ae F hf hpos hsum] with x hx
  have hh := hx.tendsto_atTop_zero.sqrt
  rw [tendsto_zero_iff_abs_tendsto_zero]
  simpa only [Function.comp_def,F,Nat.cast_pow,←div_pow,Real.sqrt_sq_eq_abs,Real.sqrt_zero] using hh

private theorem increments {y : ℕ → ℝ} {K : ℝ} (hy : ∀ n, |y (n+1)-y n| ≤ K)
    (m n : ℕ) (hmn : m≤n) : |y n-y m| ≤ ((n:ℝ)-m)*K := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    calc
      _ ≤ |y (n+1)-y n| + |y n-y m| := abs_sub_le _ _ _
      _ ≤ _ := (add_le_add (hy n) ih).trans_eq (by push_cast; ring)

private theorem sqrt_top : Tendsto Nat.sqrt atTop atTop := by
  apply tendsto_atTop.2
  intro m
  exact (eventually_ge_atTop (m^2)).mono fun n hn => Nat.le_sqrt'.mpr hn

theorem interpolate_squares {y : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hy : ∀ n, |y (n+1)-y n| ≤ K)
    (hs : Tendsto (fun k : ℕ => y (k^2)/(k:ℝ)^2) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => y n/n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hmain := hs.abs.comp sqrt_top
  have htail := (tendsto_const_div_atTop_nhds_zero_nat (2*K)).comp sqrt_top
  have hup : Tendsto (fun n : ℕ => |y (n.sqrt^2)/(n.sqrt:ℝ)^2| + 2*K/(n.sqrt:ℝ)) atTop (𝓝 0) := by
    simpa using hmain.add htail
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
  · exact Eventually.of_forall fun n => abs_nonneg _
  filter_upwards [sqrt_top.eventually (eventually_ge_atTop 1)] with n hn
  let k := n.sqrt
  have hk0 : (0:ℝ)<k := by exact_mod_cast (show 0<k from hn)
  have hkn : k^2≤n := Nat.le_sqrt'.mp (le_refl _)
  have h₁ : (k:ℝ)^2 ≤ n := by exact_mod_cast hkn
  have h₂ : (n:ℝ) - (k:ℝ)^2 ≤ 2*k := by
    have he : n ≤ k^2+2*k := by have he := Nat.lt_succ_sqrt' n; dsimp [k]; nlinarith
    exact sub_le_iff_le_add.mpr (by rw [add_comm]; exact_mod_cast he)
  have hn0 : (0:ℝ)<n := lt_of_lt_of_le (sq_pos_of_pos hk0) h₁
  have hi := increments hy (k^2) n hkn
  push_cast at hi
  have yb : |y n| ≤ |y (k^2)| + (n-(k:ℝ)^2)*K := by
    have ht := abs_sub_le (y n) (y (k^2)) 0
    simp only [sub_zero] at ht
    linarith
  change |y n/(n:ℝ)| ≤ |y (k^2)/(k:ℝ)^2| + 2*K/(k:ℝ)
  rw [abs_div,abs_of_pos hn0,abs_div,abs_of_pos (sq_pos_of_pos hk0)]
  calc
    _ ≤ (|y (k^2)| + ((n:ℝ)-(k:ℝ)^2)*K)/n := div_le_div_of_nonneg_right yb hn0.le
    _ = |y (k^2)|/(n:ℝ) + (((n:ℝ)-(k:ℝ)^2)*K)/(n:ℝ) := add_div _ _ _
    _ ≤ _ := by
      apply add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hk0) h₁)
      calc
        _ ≤ (2*(k:ℝ)*K)/(n:ℝ) := by gcongr
        _ ≤ (2*(k:ℝ)*K)/(k:ℝ)^2 := by gcongr
        _ = _ := by field_simp

set_option maxHeartbeats 1000000 in
theorem strong_law_of_square_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : ℕ → Ω → ℝ) {r C K : ℝ} (hc : 0 ≤ C) (hk : 0 ≤ K)
    (hi : ∀ n, Integrable (fun x => (X n x - n*r)^2) P)
    (hb : ∀ n, (∫ x, (X n x - n*r)^2 ∂P) ≤ C*(n+1))
    (hstep : ∀ᵐ x ∂P, ∀ n, |X (n+1) x - X n x| ≤ K) :
    ∀ᵐ x ∂P, Tendsto (fun n : ℕ => X n x/n) atTop (𝓝 r) := by
  filter_upwards [hstep,square_subsequence X hc hi hb] with x hx hq
  let y (n : ℕ) := X n x - n*r
  have hy n : |y (n+1) - y n| ≤ K + |r| := by
    have he : y (n+1)-y n = (X (n+1) x-X n x)-r := by dsimp [y]; push_cast; ring
    rw [he]
    exact (abs_sub _ _).trans (add_le_add (hx n) (le_refl _))
  have hs := interpolate_squares (add_nonneg hk (abs_nonneg _)) hy
      (by simpa only [y,Nat.cast_pow] using hq)
  have hlim := hs.add (tendsto_const_nhds (x:=r))
  simp only [zero_add] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ne_atTop (0:ℕ)] with n hn
  dsimp [y]
  field_simp [Nat.cast_ne_zero.mpr hn]; ring

end AntiStrong

namespace AntiStream
open Filter MeasureTheory ProbabilityTheory AntiPath
open scoped ENNReal Topology
noncomputable section










theorem positive_of_valid {r : Rates} (h : Valid r) : Positive r := ⟨h.lam,h.mu,h.a,h.v⟩

private theorem atom_nonneg {r : Rates} (h : Positive r) (e : Event) : 0 ≤ probability r e := by
  have hs : 0 ≤ AntiDynamics.scale r.lam r.mu r.a r.v := by
    unfold AntiDynamics.scale; linarith [h.lam,h.mu,h.a,h.v]
  cases e <;> exact div_nonneg (by first | exact h.lam.le | exact h.mu.le | exact h.a.le | exact h.v.le) hs

private theorem atom_normalized {r : Rates} (h : Positive r) : ∑ e, probability r e = 1 := by
  have hu : (Finset.univ : Finset Event) = {.arrival,.service,.anti,.leave} := by decide
  have hs : AntiDynamics.scale r.lam r.mu r.a r.v ≠ 0 := by
    unfold AntiDynamics.scale; linarith [h.lam,h.mu,h.a,h.v]
  simp [hu,probability,←add_div]
  field_simp [hs]; unfold AntiDynamics.scale; ring

theorem atom_prob {r : Rates} (h : Positive r) : IsProbabilityMeasure (atomMeasure r) := by
  constructor
  simp only [atomMeasure,Measure.finsetSum_apply,Measure.smul_apply,Measure.dirac_apply_of_mem,
    Set.mem_univ,smul_eq_mul,mul_one,← ENNReal.ofReal_sum_of_nonneg (fun e _ => atom_nonneg h e),
    atom_normalized h,ENNReal.ofReal_one]

theorem stream_prob {r : Rates} (h : Positive r) : IsProbabilityMeasure (streamLaw r) := by
  let := atom_prob h
  unfold streamLaw; infer_instance

private theorem atom_singleton {r : Rates} (e : Event) :
    atomMeasure r {e} = ENNReal.ofReal (probability r e) := by
  classical
  simp [atomMeasure,Measure.finsetSum_apply,Measure.smul_apply,Set.indicator_apply]



private def asFin (n : ℕ) : ↥(Finset.range n) ≃ Fin n where
  toFun i := ⟨i.1,Finset.mem_range.mp i.2⟩
  invFun i := ⟨i.1,Finset.mem_range.mpr i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem prefix_law {r : Rates} (h : Positive r) (N : ℕ) : MeasurePreserving (firstEvents N)
    (streamLaw r) (Measure.pi fun _ : Fin N => atomMeasure r) := by
  let := atom_prob h
  let ν := atomMeasure r
  have h₁ : MeasurePreserving (Finset.range N).restrict (streamLaw r)
      (Measure.pi fun _ : ↥(Finset.range N) => ν) :=
    ⟨Finset.measurable_restrict _,Measure.infinitePi_map_restrict _⟩
  have h₂ := measurePreserving_piCongrLeft (fun _ : Fin N => ν) (asFin N)
  convert h₂.comp h₁ using 1
  ext ω i
  rw [Function.comp_apply,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply]
  rfl

theorem integral_prefix {r : Rates} (h : Positive r) (N : ℕ) (f : Word N → ℝ) :
    (∫ ω, f (firstEvents N ω) ∂streamLaw r) = expectation r N f := by
  let := atom_prob h
  have hp := prefix_law h N
  have hf : Measurable f := .of_discrete
  rw [←integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable, hp.map_eq, integral_fintype Integrable.of_finite]
  unfold expectation
  apply Finset.sum_congr rfl
  intro w _
  simp only [Measure.real,Measure.pi_singleton,atom_singleton, ENNReal.toReal_prod,ENNReal.toReal_ofReal (atom_nonneg h _),
    smul_eq_mul,weight]

end
end AntiStream

namespace AntiSample
open Filter MeasureTheory AntiPath AntiStream
open scoped Topology
noncomputable section

theorem snoc_stream (n : ℕ) (ω : ℕ → Event) :
    firstEvents (n+1) ω = Fin.snoc (firstEvents n ω) (ω n) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [firstEvents]

theorem count_step (cost : ℕ → Event → ℝ) (n s : ℕ) (ω : ℕ → Event) :
    count cost (n+1) s (firstEvents (n+1) ω) = count cost n s (firstEvents n ω) +
      cost (endpoint n s (firstEvents n ω)) (ω n) := by
  rw [snoc_stream,count_snoc]

theorem integrable_first {r : Rates} (h : Positive r) (n : ℕ) (f : Word n → ℝ) :
    Integrable (fun ω => f (firstEvents n ω)) (streamLaw r) := by
  let := atom_prob h
  exact (prefix_law h n).integrable_comp_of_integrable Integrable.of_finite

theorem almost_sure_fraction {r : Rates} (h : Valid r) (s : ℕ) :
    ∀ᵐ ω ∂streamLaw r, Tendsto (fun n : ℕ => deletions n s (firstEvents n ω) /
      removals n s (firstEvents n ω)) atTop (𝓝 (q r)) := by
  let D := fun n ω => deletions n s (firstEvents n ω)
  let R := fun n ω => removals n s (firstEvents n ω)
  let Y := fun n ω => D n ω - q r*R n ω
  let K := 21+6*(s:ℝ)^2
  have hp := positive_of_valid h
  have large (n : ℕ) : 21*(n:ℝ)+6*(s:ℝ)^2 ≤ K*(n+1) := by
    unfold K
    nlinarith [mul_nonneg (sq_nonneg (s:ℝ)) (Nat.cast_nonneg (α:=ℝ) n)]
  have hz (n : ℕ) : ∫ ω, (Y n ω-(n:ℝ)*0)^2 ∂streamLaw r ≤ K*(n+1) := by
    simp only [mul_zero,sub_zero]
    exact (integral_prefix hp n (fun w => (deletions n s w-q r*removals n s w)^2)).le.trans
      ((deleted_mse h n s).trans (large n))
  have ht (n : ℕ) : ∫ ω, (R n ω-(n:ℝ)*arrivalRate r)^2 ∂streamLaw r ≤ K*(n+1) :=
    (integral_prefix hp n _).le.trans ((removal_mse h n s).trans (large n))
  have ir (n : ℕ) : Integrable (fun ω => (R n ω - n*arrivalRate r)^2) (streamLaw r) :=
    integrable_first hp n (fun w => (removals n s w-n*arrivalRate r)^2)
  have iy (n : ℕ) : Integrable (fun ω => (Y n ω - n*0)^2) (streamLaw r) :=
    integrable_first hp n (fun w => ((deletions n s w-q r*removals n s w)-(n:ℝ)*0)^2)
  have rb (ω : ℕ → Event) (n : ℕ) : |R (n+1) ω-R n ω| ≤ 1 := by
    dsimp only [R,removals]; rw [count_step,add_sub_cancel_left]
    obtain ⟨_,_,h₀,h₁⟩ := marks (endpoint n s (firstEvents n ω)) (ω n)
    rwa [abs_of_nonneg h₀]
  have yb (ω : ℕ → Event) (n : ℕ) : |Y (n+1) ω-Y n ω| ≤ 1+|q r| := by
    let z := endpoint n s (firstEvents n ω)
    have he : Y (n+1) ω-Y n ω = deleted z (ω n)-q r*removed z (ω n) := by
      dsimp [Y,D,R,z,deletions,removals]; rw [count_step,count_step]; ring
    rw [he]
    obtain ⟨ha,hb,hc,hd⟩ := marks z (ω n)
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg ha,abs_mul,abs_of_nonneg hc]
    exact add_le_add hb (by nlinarith [mul_nonneg (abs_nonneg (q r)) (sub_nonneg.mpr hd)])
  have hk : 0 ≤ K := by unfold K; positivity
  have ylaw := AntiStrong.strong_law_of_square_bound Y hk (by positivity : 0 ≤ 1+|q r|) iy hz (ae_of_all _ yb)
  have rlaw := AntiStrong.strong_law_of_square_bound R hk (by norm_num : (0:ℝ) ≤ 1) ir ht (ae_of_all _ rb)
  have ha : 0 < arrivalRate r := by
    apply div_pos h.lam; unfold AntiDynamics.scale; linarith [h.lam,h.mu,h.a,h.v]
  filter_upwards [ylaw,rlaw] with ω hy hr
  have dlaw : Tendsto (fun n : ℕ => D n ω / n) atTop (𝓝 (q r*arrivalRate r)) := by
    have fin := hy.add (hr.const_mul (q r))
    rw [zero_add] at fin
    exact fin.congr (fun n => by dsimp [Y]; ring)
  have lim := dlaw.div hr ha.ne'
  rw [mul_div_cancel_right₀ _ ha.ne'] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  dsimp only [D,R]; exact div_div_div_cancel_right₀ (show (n:ℝ) ≠ 0 by exact_mod_cast hn.ne') _ _
end
end AntiSample

namespace AntiStreamOverload
open AntiPath AntiStream AntiDynamics AntiOverload Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal
noncomputable section
variable {r : Rates}

def state (s n : ℕ) (ω : ℕ→Event) : ℕ := endpoint n s (firstEvents n ω)

theorem busy_eventually (h : Positive r) (hover : r.mu+r.a<r.lam) (s : ℕ) :
    ∀ᵐ ω ∂streamLaw r, ∀ᶠ n in atTop, 2 ≤ state s n ω := by
  let := stream_prob h
  apply ae_eventually_busy (streamLaw r) (state s) h.lam h.mu h.a h.v hover s
  intro n
  let T := {ω | state s n ω≤1}
  have hmT : MeasurableSet T := (prefix_law h n).measurable
    (show MeasurableSet {w : Word n | endpoint n s w≤1} from .of_discrete)
  have he := (integral_prefix h n (fun w => low (endpoint n s w))).trans
    (terminal_mean_unconditional r n s low)
  have hr : (streamLaw r).real T = eval (step r.lam r.mu r.a r.v) n low s := by
    rw [←he,←integral_indicator_one hmT]
    apply integral_congr_ae
    exact Eventually.of_forall fun ω => by
      by_cases hh : state s n ω ≤ 1
      · have hh' : ω∈T := hh
        rw [Set.indicator_of_mem hh']; change 1= if state s n ω≤1 then 1 else 0; simp [hh]
      · have hh' : ω∉T := hh
        rw [Set.indicator_of_notMem hh']; change 0= if state s n ω≤1 then 1 else 0; simp [hh]
  change streamLaw r T = _
  rw [←hr,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

private def mark (e e' : Event) : ℝ := if e'=e then 1 else 0

private theorem event_law (h : Positive r) (e : Event) :
    ∀ᵐ ω ∂streamLaw r, Tendsto (fun n : ℕ => (∑ i ∈ range n, mark e (ω i))/(n:ℝ)) atTop
      (𝓝 (probability r e)) := by
  let := atom_prob h
  let := stream_prob h
  let X (i : ℕ) (ω : ℕ→Event) := mark e (ω i)
  have m (i : ℕ) : MeasurePreserving (fun ω : ℕ→Event => ω i) (streamLaw r) (atomMeasure r) :=
    ⟨measurable_pi_apply _,Measure.infinitePi_map_eval (fun _ : ℕ => atomMeasure r) i⟩
  have mg : Measurable (mark e) := .of_discrete
  have hInd : iIndepFun X (streamLaw r) := iIndepFun_infinitePi (fun _ => mg)
  have hId (i : ℕ) : IdentDistrib (X i) (X 0) (streamLaw r) (streamLaw r) := by
    exact (show IdentDistrib (fun ω : ℕ→Event => ω i) (fun ω : ℕ→Event => ω 0) (streamLaw r) (streamLaw r)
      from ⟨(m i).measurable.aemeasurable,(m 0).measurable.aemeasurable,(m i).map_eq.trans (m 0).map_eq.symm⟩).comp mg
  have hi : Integrable (X 0) (streamLaw r) := by
    apply (integrable_const (1:ℝ)).mono' (mg.comp (m 0).measurable).aestronglyMeasurable
    exact ae_of_all _ fun ω => by change |if ω 0=e then (1:ℝ) else 0| ≤ 1; split <;> norm_num
  have H := strong_law_ae_real X hi (fun i j hij => hInd.indepFun hij) hId
  have ma : (∫ ω,X 0 ω ∂streamLaw r) = ∫ x, mark e x ∂atomMeasure r := by
    rw [←(m 0).map_eq,integral_map (m 0).measurable.aemeasurable mg.aestronglyMeasurable]
  have hS : 0<scale r.lam r.mu r.a r.v := by unfold scale; linarith [h.lam,h.mu,h.a,h.v]
  have hp : 0≤probability r e := by cases e <;> apply div_nonneg _ hS.le <;>
                                    first | exact h.lam.le | exact h.mu.le | exact h.a.le | exact h.v.le
  have hv : (∫ x,mark e x ∂atomMeasure r)=probability r e := by
    let T : Set Event := {e}
    have he : mark e = T.indicator (fun _ => (1:ℝ)) := by
      funext x; simp [mark,T,Set.indicator_apply]
    rw [he,integral_indicator (show MeasurableSet T from MeasurableSet.singleton e),setIntegral_one_eq_measureReal,measureReal_def]
    simp [T,atomMeasure,Measure.finsetSum_apply,Measure.smul_apply,Set.indicator_apply,hp]
  rw [ma,hv] at H
  exact H

private theorem count_prefix (f : ℕ→Event→ℝ) (s : ℕ) (ω : ℕ→Event) (n : ℕ) :
    count f n s (firstEvents n ω) = ∑ i ∈ range n, f (state s i ω) (ω i) := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have hsn : firstEvents (n+1) ω = Fin.snoc (firstEvents n ω) (ω n) := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [firstEvents]
    rw [hsn,count_snoc,ih,Finset.sum_range_succ]; rfl

private theorem transfer {s : ℕ} {ω : ℕ→Event} (hb : ∀ᶠ n in atTop, 2 ≤ state s n ω)
    (f : ℕ→Event→ℝ) (g : Event→ℝ) (he : ∀ k e, 2≤k → f k e=g e) {p : ℝ}
    (hf : Tendsto (fun n : ℕ => (∑ i ∈ range n,g (ω i))/(n:ℝ)) atTop (𝓝 p)) :
    Tendsto (fun n : ℕ => count f n s (firstEvents n ω)/(n:ℝ)) atTop (𝓝 p) := by
  have hz : Tendsto (fun n : ℕ => f (state s n ω) (ω n)-g (ω n)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hb] with n hn
    rw [he _ _ hn,sub_self]
  have H := hz.cesaro.add hf
  rw [zero_add] at H
  apply H.congr
  intro n
  rw [count_prefix,Finset.sum_sub_distrib]
  ring

theorem fraction_ae (h : Positive r) (hover : r.mu+r.a<r.lam) (s : ℕ) :
    ∀ᵐ ω ∂streamLaw r, Tendsto (fun n : ℕ => deletions n s (firstEvents n ω) /
      removals n s (firstEvents n ω)) atTop (𝓝 (r.a/(r.mu+r.a))) := by
  filter_upwards [busy_eventually h hover s,event_law h Event.anti,event_law h Event.service] with ω hb ha hm
  have hd := transfer hb deleted (mark .anti) (fun k e hk => by
    cases e <;> simp [deleted,mark,hk,show k≠0 by omega]) ha
  have hsum := ha.add hm
  have hraw : Tendsto (fun n : ℕ => (∑ i ∈ range n,(mark .anti (ω i)+mark .service (ω i)))/(n:ℝ))
      atTop (𝓝 (probability r .anti+probability r .service)) := by
    simpa only [Finset.sum_add_distrib,add_div] using hsum
  have hr := transfer hb removed (fun e => mark .anti e + mark .service e) (fun k e hk => by
    cases e <;> simp [removed,deleted,mark,hk,show k≠0 by omega]) hraw
  have hs : 0<scale r.lam r.mu r.a r.v := by unfold scale; linarith [h.lam,h.mu,h.a,h.v]
  have he : probability r .anti + probability r .service = (r.mu+r.a)/scale r.lam r.mu r.a r.v := by
    unfold probability; ring
  rw [he] at hr
  have H := hd.div hr (div_pos (add_pos h.mu h.a) hs).ne'
  change Tendsto _ _ (𝓝 ((r.a/scale r.lam r.mu r.a r.v)/((r.mu+r.a)/scale r.lam r.mu r.a r.v))) at H
  rw [div_div_div_cancel_right₀ hs.ne'] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hn.ne') _ _

end
end AntiStreamOverload

end OMA.S_mo_210007

open OMA.S_mo_210007
open AntiPath AntiStream

theorem OMA.solution : type_of% @OMA.S_mo_210007.main := by
  intro r h
  refine ⟨fun p => AntiStationary.stationary_iff h.lam.le h.a.le (add_pos h.v h.lam)
    (add_pos h.mu h.a), fun p hp => AntiFlux.flux h.lam h.mu h.a h.v hp, ?_, ?_⟩
  · intro s
    by_cases ho : r.mu+r.a < r.lam
    · rw [if_pos ho]
      exact AntiStreamOverload.fraction_ae h ho s
    · rw [if_neg ho]
      exact AntiSample.almost_sure_fraction ⟨h.lam,h.mu,h.a,h.v,le_of_not_gt ho⟩ s
  · intro hs N s
    have hv : Valid r := ⟨h.lam,h.mu,h.a,h.v,hs⟩
    exact ⟨deleted_mse hv N s,removal_mse hv N s⟩
