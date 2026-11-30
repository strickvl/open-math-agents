import OMAStatements.S_mo_110769

open Finset

namespace MinwiseMoments

noncomputable section

variable {R A : Type*} [Fintype R] [DecidableEq A]

/-- Ranks number the positions in a row in increasing order. -/
def after (rank : R → A → ℕ) (row : R) (x a : A) : ℝ :=
  if rank row x < rank row a then 1 else 0

def event (rank : R → A → ℕ) (row : R) (x : A) (J : Finset A) : ℝ :=
  if ∀ a ∈ J, rank row x < rank row a then 1 else 0

def raw (rank : R → A → ℕ) (x : A) (J : Finset A) : ℝ :=
  ∑ row, event rank row x J

def wins (rank : R → A → ℕ) (S : Finset A) (a : A) : ℝ :=
  raw rank a (S.erase a)

def contrast (rank : R → A → ℕ) (row : R) (x : A) : List (A × A) → ℝ
  | [] => 1
  | (a,b) :: ps => (after rank row x a - after rank row x b)*contrast rank row x ps

/-- Signed monomial expansion, with repeated variables collapsed by set union. -/
def expand (F : Finset A → ℝ) : List (A × A) → Finset A → ℝ
  | [], J => F J
  | (a,b) :: ps, J => expand F ps (insert a J) - expand F ps (insert b J)

theorem sum_wins (rank : R → A → ℕ) (hr : ∀ i, Function.Injective (rank i))
    (S : Finset A) (hn : S.Nonempty) : ∑ a ∈ S, wins rank S a = Fintype.card R := by
  classical
  unfold wins raw
  rw [sum_comm]
  have h (i : R) : ∑ a ∈ S, event rank i a (S.erase a) = 1 := by
    obtain ⟨b, hb, hmin⟩ := S.exists_min_image (rank i) hn
    have he : ∀ a ∈ S.erase b, rank i b < rank i a := by
      intro a ha
      obtain ⟨hne, ham⟩ := mem_erase.mp ha
      exact lt_of_le_of_ne (hmin a ham) (fun h => hne ((hr i h).symm))
    rw [sum_eq_single b]
    · simp only [event, if_pos he]
    · intro a ha hab
      have hu : ¬∀ v ∈ S.erase a, rank i a < rank i v := by
        intro H
        exact (not_lt_of_ge (hmin a ha)) (H b (mem_erase.mpr ⟨Ne.symm hab, hb⟩))
      simp only [event, if_neg hu]
    · simp [hb]
  simp [h]

/-- Pairwise spread on each live set bounds error from the uniform first-place count. -/
theorem raw_error (rank : R → A → ℕ) (hr : ∀ i, Function.Injective (rank i))
    (g : ℝ) (hs : ∀ (S : Finset A) (a b : A), a ∈ S → b ∈ S →
      |wins rank S a - wins rank S b| ≤ g)
    (x : A) (J : Finset A) (hx : x ∉ J) :
    |raw rank x J - (Fintype.card R : ℝ)/(J.card+1)| ≤ g := by
  let S := insert x J
  have hxm : x ∈ S := mem_insert_self _ _
  have hraw : wins rank S x = raw rank x J := by simp [wins, S, hx]
  have hcard : (S.card:ℝ) = J.card+1 := by simp [S, hx]
  have hsum := sum_wins rank hr S ⟨x,hxm⟩
  have hb (y : A) (hy : y ∈ S) := abs_le.mp (hs S x y hxm hy)
  have h₁ := sum_le_sum (s := S) (fun i hi => (hb i hi).1)
  have h₂ := sum_le_sum (s := S) (fun i hi => (hb i hi).2)
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, hsum, hraw, hcard] at h₁ h₂
  rw [abs_le]
  have hpos : 0 < (J.card:ℝ)+1 := by positivity
  constructor
  · apply le_of_sub_nonneg
    field_simp
    nlinarith only [h₂,h₁]
  · apply le_of_sub_nonneg
    field_simp
    nlinarith only [h₂,h₁]

omit [Fintype R] in
private theorem event_insert (rank : R → A → ℕ) (i : R) (x a : A) (J : Finset A) :
    event rank i x (insert a J) = after rank i x a * event rank i x J := by
  by_cases h : rank i x < rank i a <;> by_cases h' : ∀ b ∈ J, rank i x < rank i b <;>
    simp [event, after, h, h']

theorem expand_raw (rank : R → A → ℕ) (x : A) (ps : List (A×A)) (J : Finset A) :
    expand (raw rank x) ps J = ∑ i, event rank i x J * contrast rank i x ps := by
  induction ps generalizing J with
  | nil => simp [expand, raw, contrast]
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    simp only [expand, ih, ← sum_sub_distrib, contrast, event_insert]
    apply sum_congr rfl
    intro i _
    ring

private theorem expansion_error (F G : Finset A → ℝ) (g : ℝ) (x : A)
    (h : ∀ J, x ∉ J → |F J-G J| ≤ g) (ps : List (A×A))
    (hp : ∀ p ∈ ps, p.1 ≠ x ∧ p.2 ≠ x) (J : Finset A) (hJ : x ∉ J) :
    |expand F ps J - expand G ps J| ≤ (2:ℝ)^ps.length * g := by
  induction ps generalizing J with
  | nil => simpa [expand] using h J hJ
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    obtain ⟨ha,hb⟩ := hp (a,b) (by simp)
    have hs := fun p (h : p ∈ ps) => hp p (List.mem_cons_of_mem _ h)
    have hA := ih hs (insert a J) (by simp [Ne.symm ha,hJ])
    have hB := ih hs (insert b J) (by simp [Ne.symm hb,hJ])
    simp only [expand, List.length_cons, pow_succ]
    have htriangle := abs_sub_le (expand F ps (insert a J)-expand G ps (insert a J))
      0 (expand F ps (insert b J)-expand G ps (insert b J))
    simp only [sub_zero, zero_sub, abs_neg] at htriangle
    rw [show expand F ps (insert a J) - expand F ps (insert b J) -
        (expand G ps (insert a J) - expand G ps (insert b J)) =
        (expand F ps (insert a J)-expand G ps (insert a J)) -
        (expand F ps (insert b J)-expand G ps (insert b J)) by ring]
    linarith

omit [Fintype R] [DecidableEq A] in
theorem contrast_append (rank : R → A → ℕ) (i : R) (x : A) (T U : List (A×A)) :
    contrast rank i x (T++U) = contrast rank i x T * contrast rank i x U := by
  induction T with
  | nil => simp [contrast]
  | cons p T ih => obtain ⟨a,b⟩ := p; simp [contrast, ih, mul_assoc]

theorem gram_error (rank : R → A → ℕ) (hr : ∀ i, Function.Injective (rank i))
    (g : ℝ) (hs : ∀ (S : Finset A) (a b : A), a ∈ S → b ∈ S →
      |wins rank S a - wins rank S b| ≤ g)
    (x : A) (T U : List (A×A)) (hp : ∀ p ∈ T++U, p.1 ≠ x ∧ p.2 ≠ x) :
    |(∑ i, contrast rank i x T * contrast rank i x U) -
      expand (fun J => (Fintype.card R:ℝ)/(J.card+1)) (T++U) ∅| ≤
      (2:ℝ)^(T.length+U.length)*g := by
  have H := expansion_error _ _ g x (raw_error rank hr g hs x) (T++U) hp ∅ (by simp)
  simpa [expand_raw, event, contrast_append] using H

/-- The endpoints in the remaining contrast factors avoid the indicated bucket. -/
def Fresh (a : A) (ps : List (A×A)) : Prop := ∀ p ∈ ps, a ≠ p.1 ∧ a ≠ p.2

theorem expand_perm (F : Finset A → ℝ) {l l' : List (A×A)} (h : l.Perm l') (J : Finset A) :
    expand F l J = expand F l' J := by
  induction h generalizing J with
  | nil => rfl
  | cons p _ ih => obtain ⟨a,b⟩ := p; simp only [expand, ih]
  | swap p q ps =>
    obtain ⟨a,b⟩ := p
    obtain ⟨c,d⟩ := q
    simp only [expand]
    rw [insert_comm a c, insert_comm b c, insert_comm a d, insert_comm b d]
    ring
  | trans _ _ h₁ h₂ => exact (h₁ J).trans (h₂ J)

private theorem expand_fresh (f : ℕ → ℝ) (a : A) (ps : List (A×A))
    (h : Fresh a ps) (J : Finset A) (ha : a ∉ J) :
    expand (fun S => f S.card) ps (insert a J) =
    expand (fun S => f (S.card+1)) ps J := by
  induction ps generalizing J with
  | nil => simp [expand, ha]
  | cons p ps ih =>
    obtain ⟨b,c⟩ := p
    obtain ⟨hb,hc⟩ := h (b,c) (by simp)
    have ht : Fresh a ps := fun p hp => h p (List.mem_cons_of_mem _ hp)
    simp only [expand]
    rw [insert_comm b a, insert_comm c a, ih ht _ (by simp [hb,ha]), ih ht _ (by simp [hc,ha])]

/-- A reference moment vanishes whenever some pair occurs once and shares neither endpoint
with any other factor. -/
theorem off_diagonal (f : ℕ → ℝ) (l ps : List (A×A)) (a b : A)
    (hp : l.Perm ((a,b)::ps)) (ha : Fresh a ps) (hb : Fresh b ps) :
    expand (fun S => f S.card) l ∅ = 0 := by
  rw [expand_perm _ hp, expand, expand_fresh _ _ _ ha _ (by simp), expand_fresh _ _ _ hb _ (by simp)]
  exact sub_self _

private theorem expand_linear (F G : Finset A → ℝ) (ps : List (A×A)) (J : Finset A) :
    expand (fun S => 2*(F S-G S)) ps J = 2*(expand F ps J-expand G ps J) := by
  induction ps generalizing J with
  | nil => rfl
  | cons p ps ih => obtain ⟨a,b⟩ := p; simp only [expand, ih]; ring

private theorem expand_pair (f : ℕ → ℝ) (a b : A) (hab : a ≠ b) (ps : List (A×A))
    (ha : Fresh a ps) (hb : Fresh b ps) :
    expand (fun S => f S.card) ((a,b)::(a,b)::ps) ∅ =
    expand (fun S => 2*(f (S.card+1)-f (S.card+2))) ps ∅ := by
  simp only [expand, insert_idem]
  have h₁ := expand_fresh f a ps ha ∅ (by simp)
  have h₂ := expand_fresh f b ps hb ∅ (by simp)
  have h₃ := expand_fresh f b ps hb (insert a ∅) (by simp [hab.symm])
  have h₄ := expand_fresh f a ps ha (insert b ∅) (by simp [hab])
  have h₅ := expand_fresh (fun i => f (i+1)) a ps ha ∅ (by simp)
  have h₆ := expand_fresh (fun i => f (i+1)) b ps hb ∅ (by simp)
  rw [h₃,h₄,h₁,h₂,h₅,h₆, expand_linear]
  ring

/-- Pair lists with two new, distinct buckets at each step. -/
def DisjointPairs : List (A×A) → Prop
  | [] => True
  | (a,b):: ps => a ≠ b ∧ Fresh a ps ∧ Fresh b ps ∧ DisjointPairs ps

private def moment (t k : ℕ) : ℝ :=
  2^t * t.factorial * (k+t).factorial / (k+2*t+1).factorial

private theorem moment_zero (k : ℕ) : moment 0 k = 1/((k:ℝ)+1) := by
  simp [moment, Nat.factorial_succ, Nat.factorial_ne_zero, div_eq_mul_inv, mul_comm]

private theorem moment_succ (t k : ℕ) :
    2*(moment t (k+1) - moment t (k+2)) = moment (t+1) k := by
  unfold moment
  rw [show k+1+t = (k+t)+1 by omega, show k+2+t = ((k+t)+1)+1 by omega,
    show k+(t+1) = (k+t)+1 by omega, show k+1+2*t+1 = (k+2*t+1)+1 by omega,
    show k+2+2*t+1 = ((k+2*t+1)+1)+1 by omega,
    show k+2*(t+1)+1 = ((k+2*t+1)+1)+1 by omega]
  simp only [Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_succ]
  have hf : (↑(k+2*t+1).factorial:ℝ) ≠ 0 := by positivity
  field_simp
  push_cast
  ring

private theorem diagonal_all (m : ℝ) (t : ℕ) (ps : List (A×A))
    (hp : DisjointPairs ps) :
    expand (fun S => m*moment t S.card) (ps++ps) ∅ = m*moment (t+ps.length) 0 := by
  induction ps generalizing t with
  | nil => simp [expand]
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    obtain ⟨hab,ha,hb,ht⟩ := hp
    have fresh (d : A) (hd : Fresh d ps) : Fresh d (ps++ps) := by
      intro p hp; apply hd p; simpa using hp
    have hperm : (((a,b)::ps) ++ (a,b)::ps).Perm ((a,b)::(a,b)::(ps++ps)) :=
      List.Perm.cons _ List.perm_middle
    rw [expand_perm _ hperm, expand_pair (fun k => m*moment t k) _ _ hab _ (fresh a ha) (fresh b hb)]
    have hstep (S : Finset A) :
        2*(m*moment t (S.card+1)-m*moment t (S.card+2)) = m*moment (t+1) S.card := by
      rw [← moment_succ]; ring
    simp only [hstep, ih (t+1) ht, List.length_cons]
    congr 2; omega

/-- Exact ideal squared norm for disjoint bucket pairs. -/
theorem diagonal (m : ℝ) (ps : List (A×A)) (hp : DisjointPairs ps) :
    expand (fun S => m/(S.card+1)) (ps++ps) ∅ =
      m * (2^ps.length * (ps.length.factorial:ℝ)^2 / (2*ps.length+1).factorial) := by
  have H := diagonal_all m 0 ps hp
  simp only [moment_zero] at H
  simpa [moment, div_eq_mul_inv, pow_two, mul_assoc] using H

end

end MinwiseMoments



open Finset Matrix
open scoped BigOperators

namespace MinwiseRank

noncomputable def gram {ρ ι : Type*} [Fintype ρ] (V : ρ → ι → ℝ) (i j : ι) : ℝ :=
  ∑ k, V k i * V k j

private lemma trace_square_eq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (hs : ∀ i j, A j i = A i j) : (A*A).trace = ∑ i, ∑ j, (A i j)^2 := by
  unfold Matrix.trace
  apply sum_congr rfl
  intro i _
  change (∑ j, A i j * A j i) = _
  exact sum_congr rfl (fun j _ => by rw [hs i j, sq])

/-- A real family of column vectors, with one coordinate per row. -/
theorem frame_trace {ρ ι : Type*} [Fintype ρ] [Fintype ι] (V : ρ → ι → ℝ) :
    (∑ i, gram V i i)^2 ≤ (Fintype.card ρ : ℝ) * ∑ i, ∑ j, (gram V i j)^2 := by
  classical
  let A : Matrix ρ ι ℝ := V
  let R := A*A.transpose
  let G := A.transpose*A
  have hr (i j : ρ) : R j i = R i j := by simp [R,Matrix.mul_apply,mul_comm]
  have hg (i j : ι) : G j i = G i j := by simp [G,Matrix.mul_apply,mul_comm]
  have hGram (i j : ι) : G i j = gram V i j := rfl
  have heq : (R*R).trace = (G*G).trace := by
    dsimp [R,G]
    rw [← Matrix.mul_assoc,Matrix.trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  calc
    _ = R.trace^2 := by
      change (A.transpose*A).trace^2 = (A*A.transpose).trace^2
      rw [Matrix.trace_mul_comm A A.transpose]
    _ ≤ (Fintype.card ρ : ℝ) * ∑ k, (R k k)^2 := by
      simpa [Matrix.trace] using (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun k => R k k))
    _ ≤ (Fintype.card ρ : ℝ) * ∑ k, ∑ l, (R k l)^2 := by
      gcongr with k
      exact single_le_sum (fun l _ => sq_nonneg (R k l)) (mem_univ k)
    _ = _ := by rw [← trace_square_eq R hr,heq,trace_square_eq G hg]; simp only [hGram]

private lemma scalar_bound {m D c e T : ℝ} (hm : 1 ≤ m) (hD : 2*m ≤ D)
    (hc : 0 ≤ c) (he : 0 ≤ e) (htrace : D*(m*c-e) ≤ T)
    (hframe : T^2 ≤ m*((m*c+e)*T + D^2*e^2)) :
    c*Real.sqrt m/4 ≤ e := by
  have hm0 : 0 < m := by linarith
  have hD0 : 0 < D := by linarith
  by_contra! hf
  have hs : Real.sqrt m ≤ m :=
    Real.sqrt_le_iff.mpr ⟨hm0.le,by nlinarith [mul_nonneg hm0.le (sub_nonneg.mpr hm)]⟩
  have he' : e ≤ m*c/4 := by nlinarith [mul_le_mul_of_nonneg_left hs hc]
  have ht1 : 3*(D*m*c)/4 ≤ T := by
    nlinarith [mul_nonneg hD0.le (show 0 ≤ m*c/4-e by linarith)]
  have ht2 : D*m*c/8 ≤ T-m*(m*c+e) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hD) (mul_nonneg hm0.le hc),
      mul_nonneg hm0.le (show 0 ≤ m*c/4-e by linarith)]
  have hlo := mul_le_mul ht1 ht2 (show 0 ≤ D*m*c/8 by positivity)
      (show 0 ≤ T by linarith [show 0 ≤ D*m*c by positivity])
  have hs2 := Real.sq_sqrt hm0.le
  have he2 : 16*e^2 < c^2*m := by
    have ht := mul_self_lt_mul_self he hf
    nlinarith [congrArg (fun z : ℝ => c^2*z) hs2]
  have hstrict := mul_lt_mul_of_pos_left he2 (show 0 < m*D^2 by positivity)
  nlinarith [mul_nonneg (sq_nonneg (D*m)) (sq_nonneg c)]

/-- Uniform entrywise error in an empirical scalar multiple of the identity. -/
theorem error_lower_card {ρ ι : Type*} [Fintype ρ] [Fintype ι] (V : ρ → ι → ℝ) {c e : ℝ}
    (hm : 0 < Fintype.card ρ) (hD : 2*Fintype.card ρ ≤ Fintype.card ι) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hd : ∀ i, |gram V i i-(Fintype.card ρ : ℝ)*c| ≤ e)
    (ho : ∀ i j, i ≠ j → |gram V i j| ≤ e) :
    c*Real.sqrt (Fintype.card ρ)/4 ≤ e := by
  classical
  let m := Fintype.card ρ
  let D : ℝ := Fintype.card ι
  let T : ℝ := ∑ i, gram V i i
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hD' : 2*(m:ℝ) ≤ D := by dsimp [D,m]; exact_mod_cast hD
  have hd0 (i : ι) : 0 ≤ gram V i i :=
    sum_nonneg (fun k _ => mul_self_nonneg (V k i))
  have htrace : D*((m:ℝ)*c-e) ≤ T := by
    calc _ = ∑ _i : ι, ((m:ℝ)*c-e) := by simp [D,mul_sub]
         _ ≤ _ := sum_le_sum (fun i _ => by dsimp [m]; linarith [(abs_le.mp (hd i)).1])
  have hb (i j : ι) : (gram V i j)^2 ≤
      (if j=i then ((m:ℝ)*c+e)*gram V i i else 0) + e^2 := by
    by_cases hh : j=i
    · subst j
      simp only [if_true]
      have hu : gram V i i ≤ (m:ℝ)*c+e := by dsimp [m]; linarith [(abs_le.mp (hd i)).2]
      nlinarith [mul_le_mul_of_nonneg_right hu (hd0 i),sq_nonneg e]
    · simp only [if_neg hh,zero_add]
      apply sq_le_sq.mpr
      rw [abs_of_nonneg he]
      exact ho i j (Ne.symm hh)
  have hsum : (∑ i, ∑ j, (gram V i j)^2) ≤
      ((m:ℝ)*c+e)*T + D^2*e^2 := by
    calc _ ≤ _ := sum_le_sum (fun i _ => sum_le_sum (fun j _ => hb i j))
         _ = _ := by simp [sum_add_distrib,D,T,mul_sum,sq]; ring
  apply scalar_bound hm' hD' hc he htrace
  exact (frame_trace V).trans (mul_le_mul_of_nonneg_left hsum (by positivity))

theorem error_lower {m : ℕ} {ι : Type*} [Fintype ι] (V : Fin m → ι → ℝ) {c e : ℝ}
    (hm : 0 < m) (hD : 2*m ≤ Fintype.card ι) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hd : ∀ i, |gram V i i-(m:ℝ)*c| ≤ e)
    (ho : ∀ i j, i ≠ j → |gram V i j| ≤ e) : c*Real.sqrt m/4 ≤ e := by
  simpa using error_lower_card V (by simpa) (by simpa) hc he (by simpa) ho

end MinwiseRank


namespace MinwiseGeneral

open Finset MinwiseMoments

abbrev Bucket (b : ℕ) := Option (Fin b × Bool)

abbrev Columns (b t : ℕ) := ↥((univ : Finset (Fin b)).powersetCard t)

def bucketPair {b : ℕ} (i : Fin b) : Bucket b × Bucket b :=
  (some (i,false), some (i,true))

private def indices {b t : ℕ} (u : Columns b t) : List (Fin b) := u.1.sort (· ≤ ·)

def comparisons {b t : ℕ} (u : Columns b t) : List (Bucket b × Bucket b) :=
  (indices u).map bucketPair

private theorem length_eq {b t : ℕ} (u : Columns b t) : (comparisons u).length = t := by
  simpa [comparisons, indices] using (mem_powersetCard.mp u.property).2

private theorem fresh_map {b : ℕ} {i : Fin b} {l : List (Fin b)} (hi : i ∉ l) (q : Bool) :
    Fresh (some (i,q)) (l.map bucketPair) := by
  intro p hp
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  have hn : i ≠ j := fun h => hi (h ▸ hj)
  simp [bucketPair, hn]

private theorem disjoint_map {b : ℕ} (l : List (Fin b)) (h : l.Nodup) :
    DisjointPairs (l.map bucketPair) := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp h
    exact ⟨by simp,fresh_map hi false,fresh_map hi true,ih hl⟩

/-- Ideal diagonal probability of a column formed from t disjoint pairs. -/
noncomputable def c (t : ℕ) : ℝ :=
  2^t * (t.factorial:ℝ)^2 / (2*t+1).factorial

theorem ideal {b t : ℕ} (m : ℝ) (u v : Columns b t) :
    expand (fun J : Finset (Bucket b) => m/(J.card+1)) (comparisons u++comparisons v) ∅ =
      if u=v then m*c t else 0 := by
  classical
  by_cases huv : u=v
  · subst v
    have h := diagonal m (comparisons u) (disjoint_map _ (Finset.sort_nodup _ _))
    simpa [length_eq, c] using h
  · rw [if_neg huv]
    have hns : ¬u.val ⊆ v.val := by
      intro hh
      apply huv
      apply Subtype.ext
      apply eq_of_subset_of_card_le hh
      rw [(mem_powersetCard.mp u.property).2, (mem_powersetCard.mp v.property).2]
    obtain ⟨i,hi,hni⟩ := not_subset.mp hns
    have hL : i ∈ indices u := by simpa [indices] using hi
    have hR : i ∉ indices v := by simpa [indices] using hni
    let l := (indices u).erase i ++ indices v
    have hperm : (indices u ++ indices v).Perm (i::l) :=
      (List.perm_cons_erase hL).append_right _
    have hf : i ∉ l := by
      have hn : (indices u).Nodup := Finset.sort_nodup _ _
      simpa [l,hR] using hn.not_mem_erase (a := i)
    apply off_diagonal (fun k => m/((k:ℝ)+1)) _ (l.map bucketPair)
      (some (i,false)) (some (i,true)) _ (fresh_map hf _) (fresh_map hf _)
    simpa [comparisons, bucketPair] using hperm.map bucketPair

/-- Any m rankings of 2b+1 buckets with spread bounded by g on every live set
must incur the displayed error when there are at least 2m distinct columns. -/
theorem spread_lower {b t m : ℕ} (hm : 0 < m) (hD : 2*m ≤ b.choose t)
    (rank : Fin m → Bucket b → ℕ) (hr : ∀ i, Function.Injective (rank i))
    (g : ℝ) (hs : ∀ (S : Finset (Bucket b)) (a d : Bucket b), a ∈ S → d ∈ S →
      |wins rank S a - wins rank S d| ≤ g) :
    c t * Real.sqrt m / (4*4^t) ≤ g := by
  classical
  let V (i : Fin m) (u : Columns b t) := contrast rank i none (comparisons u)
  have hg : 0 ≤ g := by
    simpa using hs {none} none none (by simp) (by simp)
  have hdims : 2*m ≤ Fintype.card (Columns b t) := by
    simpa [Columns, card_powersetCard] using hD
  have h4 : (2:ℝ)^(t+t) = 4^t := by rw [← two_mul, pow_mul]; norm_num
  have allowed (u : Columns b t) (p : Bucket b×Bucket b) (hp : p ∈ comparisons u) :
      p.1 ≠ none ∧ p.2 ≠ none := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    simp [bucketPair]
  have he (u v : Columns b t) :
      |MinwiseRank.gram V u v - (if u=v then (m:ℝ)*c t else 0)| ≤ 4^t*g := by
    have hh := gram_error rank hr g hs none (comparisons u) (comparisons v)
      (fun p hp => (List.mem_append.mp hp).elim (allowed u p) (allowed v p))
    simpa only [MinwiseRank.gram, V, length_eq, h4, Fintype.card_fin, ideal] using hh
  have h := MinwiseRank.error_lower V hm hdims (by unfold c; positivity : 0 ≤ c t)
    (by positivity : 0 ≤ (4:ℝ)^t*g) (fun u => by simpa using he u u)
    (fun u v h => by simpa [h] using he u v)
  apply (div_le_iff₀ (by positivity : 0 < (4:ℝ)*4^t)).mpr
  linarith

/-- The same statement with each row supplied as a genuine permutation ranking. -/
theorem permutation_spread_lower {b t m : ℕ} (hm : 0 < m) (hD : 2*m ≤ b.choose t)
    (r : Fin m → Bucket b ≃ Fin (2*b+1)) (g : ℝ)
    (hs : ∀ (S : Finset (Bucket b)) (a d : Bucket b), a ∈ S → d ∈ S →
      |wins (fun i y => (r i y).val) S a - wins (fun i y => (r i y).val) S d| ≤ g) :
    c t * Real.sqrt m / (4*4^t) ≤ g :=
  spread_lower hm hD (fun i y => (r i y).val) (fun i => Fin.val_injective.comp (r i).injective) g hs

end MinwiseGeneral

open Finset Matrix
open scoped BigOperators

namespace MinwiseExactRank

abbrev Triple (A : Type*) [Fintype A] [DecidableEq A] :=
  ↥((univ : Finset A).powersetCard 3)

private theorem triple_card {A : Type*} [Fintype A] [DecidableEq A] (T : Triple A) :
    T.val.card = 3 := (mem_powersetCard.mp T.property).2

private noncomputable def incidence {A : Type*} [Fintype A] [DecidableEq A] (k : ℕ) :
    Matrix (Finset A) (Triple A) ℝ :=
  fun B T => if B ∈ T.val.powersetCard k then 1 else 0

private noncomputable def kernel {A : Type*} [Fintype A] [DecidableEq A] (k : ℕ) :
    Matrix (Triple A) (Triple A) ℝ :=
  (incidence k)ᴴ * incidence k

private theorem kernel_entry {A : Type*} [Fintype A] [DecidableEq A] (k : ℕ) (T U : Triple A) :
    kernel k T U = ((T.val ∩ U.val).card.choose k : ℝ) := by
  classical
  change (∑ B : Finset A, star (incidence k B T) * incidence k B U) = _
  calc
    _ = ∑ B : Finset A, if B ∈ (T.val ∩ U.val).powersetCard k then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro B _
      have h : B ∈ (T.val ∩ U.val).powersetCard k ↔
          B ∈ T.val.powersetCard k ∧ B ∈ U.val.powersetCard k := by
        simp [mem_powersetCard,subset_inter_iff,and_assoc,and_left_comm,and_comm]
      simp only [incidence,h]
      split_ifs <;> simp_all
    _ = _ := by simp only [sum_boole,filter_mem_eq_inter,univ_inter,card_powersetCard]

private theorem three_identity {A : Type*} [Fintype A] [DecidableEq A] :
    kernel 3 = (1 : Matrix (Triple A) (Triple A) ℝ) := by
  classical
  ext T U
  rw [kernel_entry,Matrix.one_apply]
  split_ifs with h
  · subst U
    simp [triple_card]
  · have hlt : (T.val ∩ U.val).card < 3 := by
      by_contra! hn
      have hT := eq_of_subset_of_card_le (inter_subset_left (s₂ := U.val) (s₁ := T.val))
        (by simpa [triple_card] using hn)
      have hU := eq_of_subset_of_card_le (inter_subset_right (s₁ := T.val) (s₂ := U.val))
        (by simpa [triple_card] using hn)
      exact h (Subtype.ext (hT.symm.trans hU))
    simp [Nat.choose_eq_zero_of_lt hlt]

private noncomputable def baseline {A : Type*} [Fintype A] [DecidableEq A] :
    Matrix (Triple A) (Triple A) ℝ :=
  (6:ℝ) • kernel 3 + (8:ℝ) • kernel 2 + (20:ℝ) • kernel 1 + (120:ℝ) • kernel 0

private theorem baseline_pos {A : Type*} [Fintype A] [DecidableEq A] :
    (baseline (A := A)).PosDef := by
  have hk (k : ℕ) : (kernel (A := A) k).PosSemidef :=
    posSemidef_conjTranspose_mul_self (incidence k)
  unfold baseline
  rw [three_identity]
  have h6 : ((6:ℝ) • (1 : Matrix (Triple A) (Triple A) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  exact ((h6.add_posSemidef ((hk 2).smul (by norm_num))).add_posSemidef
      ((hk 1).smul (by norm_num))).add_posSemidef ((hk 0).smul (by norm_num))

private theorem baseline_entry {A : Type*} [Fintype A] [DecidableEq A] (T U : Triple A) :
    baseline T U = 840/((T.val ∪ U.val).card+1 : ℝ) := by
  simp only [baseline,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,kernel_entry]
  have heq := card_union_add_card_inter T.val U.val
  rw [triple_card,triple_card] at heq
  have hle := card_le_card (inter_subset_left (s₁ := T.val) (s₂ := U.val))
  rw [triple_card] at hle
  generalize hd : (T.val ∩ U.val).card = k at *
  generalize hf : (T.val ∪ U.val).card = l at *
  have hl : l ≤ 6 := by omega
  interval_cases k <;> interval_cases l <;> norm_num [Nat.choose] at *

/-- Exact joint first-place counts through unions of triples require at least
one row for every triple of comparison labels. -/
theorem triple_rank {A R : Type*} [Fintype A] [DecidableEq A] [Fintype R]
    (V : R → Triple A → ℝ) (hm : 0 < Fintype.card R)
    (h : ∀ T U, (∑ i, V i T * V i U) =
      (Fintype.card R : ℝ)/((T.val ∪ U.val).card+1)) :
    (Fintype.card A).choose 3 ≤ Fintype.card R := by
  classical
  let X : Matrix R (Triple A) ℝ := V
  have heq : Xᴴ*X = ((Fintype.card R:ℝ)/840) • baseline := by
    ext T U
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,star_trivial,Matrix.smul_apply,smul_eq_mul]
    change (∑ i, V i T * V i U) = _
    rw [h,baseline_entry]
    ring
  have pos : (Xᴴ*X).PosDef := by
    rw [heq]
    exact baseline_pos.smul (by positivity)
  have hr := Matrix.rank_of_isUnit _ pos.isUnit
  have hb := Matrix.rank_le_card_height X
  rw [← Matrix.rank_conjTranspose_mul_self X,hr] at hb
  simpa [Triple,card_powersetCard] using hb

private theorem equal_load {A : Type*} (S : Finset A) (u : A → ℕ) (q : ℕ)
    (h : ∑ a ∈ S, u a = S.card*q)
    (hg : ∀ a ∈ S, ∀ b ∈ S, u a ≤ u b+1) {a : A} (ha : a ∈ S) : u a = q := by
  have hm : ∑ _a ∈ S, q = S.card*q := by simp
  rcases lt_trichotomy (u a) q with hl | hh | hu
  · have hle (b : A) (hb : b ∈ S) : u b ≤ q := by have := hg b hb a ha; omega
    have hz := sum_lt_sum hle ⟨a,ha,hl⟩
    omega
  · exact hh
  · have hle (b : A) (hb : b ∈ S) : q ≤ u b := by have := hg a ha b hb; omega
    have hz := sum_lt_sum hle ⟨a,ha,hu⟩
    omega

open MinwiseMoments

private noncomputable def load {A R : Type*} [DecidableEq A] [Fintype R]
    (rank : R → A → ℕ) (S : Finset A) (a : A) : ℕ :=
  (univ.filter (fun i => ∀ b ∈ S.erase a, rank i a < rank i b)).card

private theorem wins_load {A R : Type*} [DecidableEq A] [Fintype R]
    (rank : R → A → ℕ) (S : Finset A) (a : A) :
    wins rank S a = (load rank S a : ℝ) := by
  simp only [wins,raw,event,load,sum_boole]

private theorem exact_wins {A R : Type*} [DecidableEq A] [Fintype R]
    (rank : R → A → ℕ) (hr : ∀ i, Function.Injective (rank i))
    (S : Finset A) (hg : ∀ (a b : A), a ∈ S → b ∈ S →
      |wins rank S a-wins rank S b| ≤ 1)
    (hd : S.card ∣ Fintype.card R) {a : A} (ha : a ∈ S) :
    wins rank S a = (Fintype.card R : ℝ)/S.card := by
  obtain ⟨q,hq⟩ := hd
  have h := sum_wins rank hr S ⟨a,ha⟩
  simp only [wins_load] at h
  have hh : ∑ b ∈ S, load rank S b = S.card*q := by
    rw [← hq]
    exact_mod_cast h
  have hc := equal_load S (load rank S) q hh (by
    intro c hc d hd
    have H := (abs_le.mp (hg c d hc hd)).2
    simp only [wins_load] at H
    exact_mod_cast (show (load rank S c : ℝ) ≤ (load rank S d : ℝ)+1 by linarith)) ha
  have hs0 : 0 < S.card := card_pos.mpr ⟨a,ha⟩
  rw [wins_load,hc,hq,Nat.cast_mul,eq_div_iff (by positivity)]
  ring

/-- If 1 through 7 all divide the row count, a gap of at most one forces an
exact Gram matrix on triples of rivals to the distinguished bucket. -/
theorem triple_rank_of_local_gap_one {A R : Type*} [Fintype A] [DecidableEq A] [Fintype R]
    (rank : R → Option A → ℕ) (hr : ∀ i, Function.Injective (rank i))
    (hm : 0 < Fintype.card R) (hdiv : ∀ d : ℕ, 4 ≤ d → d ≤ 7 → d ∣ Fintype.card R)
    (hg : ∀ (S : Finset (Option A)), none ∈ S → 4 ≤ S.card → S.card ≤ 7 →
      ∀ a b, a ∈ S → b ∈ S →
      |wins rank S a-wins rank S b| ≤ 1) :
    (Fintype.card A).choose 3 ≤ Fintype.card R := by
  classical
  let F (i : R) (T : Triple A) := event rank i none (T.val.image Option.some)
  apply triple_rank F hm
  intro T U
  let J := (T.val ∪ U.val).image Option.some
  let S := insert (none : Option A) J
  have hno : (none : Option A) ∉ J := by simp [J]
  have hcard : S.card = (T.val ∪ U.val).card+1 := by
    simp only [S,card_insert_of_notMem hno,J,card_image_of_injective _ (Option.some_injective A)]
  have hlow : 4 ≤ S.card := by
    have hh := card_le_card (subset_union_left (s₁ := T.val) (s₂ := U.val))
    rw [triple_card] at hh
    omega
  have hhi : S.card ≤ 7 := by
    have hle := card_union_le T.val U.val
    rw [triple_card,triple_card] at hle
    omega
  have hpivot : none ∈ S := mem_insert_self _ _
  have h := exact_wins rank hr S (hg S hpivot hlow hhi) (hdiv _ hlow hhi) hpivot
  have hp (i : R) : F i T*F i U = event rank i none J := by
    unfold F J event
    simp only [image_union,forall_mem_union]
    split_ifs <;> simp_all
  simpa only [hp,wins,raw,S,erase_insert hno,hcard,Nat.cast_add,Nat.cast_one] using h

theorem triple_rank_of_gap_one {A R : Type*} [Fintype A] [DecidableEq A] [Fintype R]
    (rank : R → Option A → ℕ) (hr : ∀ i, Function.Injective (rank i))
    (hm : 0 < Fintype.card R) (hdiv : ∀ d : ℕ, 1 ≤ d → d ≤ 7 → d ∣ Fintype.card R)
    (hg : ∀ (S : Finset (Option A)) (a b : Option A), a ∈ S → b ∈ S →
      |wins rank S a-wins rank S b| ≤ 1) :
    (Fintype.card A).choose 3 ≤ Fintype.card R :=
  triple_rank_of_local_gap_one rank hr hm (fun d hd hl => hdiv d (by omega) hl)
    (fun S _ _ _ => hg S)

theorem violation_32_840 (rank : Fin 840 → Option (Fin 31) → ℕ)
    (hr : ∀ i, Function.Injective (rank i)) :
    ∃ S : Finset (Option (Fin 31)), none ∈ S ∧ 4 ≤ S.card ∧ S.card ≤ 7 ∧
      ∃ a ∈ S, ∃ b ∈ S, 1 < |wins rank S a-wins rank S b| := by
  by_contra! hg
  have h := triple_rank_of_local_gap_one rank hr (by simp)
    (by intro d hd he; simp only [Fintype.card_fin]; interval_cases d <;> decide)
    (fun S hp hl hu a b ha hb => hg S hp hl hu a ha b hb)
  norm_num [Nat.choose] at h

theorem no_gap_one_32_840 (rank : Fin 840 → Option (Fin 31) → ℕ)
    (hr : ∀ i, Function.Injective (rank i)) :
    ¬ ∀ (S : Finset (Option (Fin 31))) (a b : Option (Fin 31)), a ∈ S → b ∈ S →
      |wins rank S a-wins rank S b| ≤ 1 := by
  intro hg
  have h := triple_rank_of_gap_one rank hr (by simp)
    (by intro d hd he; simp only [Fintype.card_fin]; interval_cases d <;> decide) hg
  norm_num [Nat.choose] at h

end MinwiseExactRank

namespace MinwiseReverse
open MinwiseMoments Finset

def two {n : ℕ} (row : Bool) (a : Fin n) : ℕ :=
  if row then a.val else n-1-a.val

lemma wins_nonneg {n : ℕ} (S : Finset (Fin n)) (a : Fin n) : 0 ≤ wins two S a := by
  unfold wins raw
  apply sum_nonneg
  intro i _
  unfold event
  split <;> norm_num

lemma two_rows {n : ℕ} (S : Finset (Fin n)) (a b : Fin n) (ha : a ∈ S) (hb : b ∈ S) :
    |wins two S a - wins two S b| ≤ 1 := by
  by_cases hab : a=b
  · simp [hab]
  have cap (x y : Fin n) (hxy : x ≠ y) (hy : y ∈ S) : wins two S x ≤ 1 := by
    have hmem : y ∈ S.erase x := mem_erase.mpr ⟨hxy.symm,hy⟩
    unfold wins raw
    rw [Fintype.sum_bool]
    unfold event
    split_ifs with h₁ h₂ h₂
    · have H := h₁ y hmem
      have G := h₂ y hmem
      simp only [two, if_true,if_false,Bool.false_eq_true] at H G
      have := x.isLt
      have := y.isLt
      omega
    all_goals norm_num
  rw [abs_le]
  constructor <;> linarith [cap a b hab hb,cap b a (Ne.symm hab) ha,wins_nonneg S a,wins_nonneg S b]
end MinwiseReverse

open Finset

namespace MinwiseSquareCounts

/-- Every row contains a two: otherwise its zero diagonal forces the row sum
strictly below the number of columns. -/
theorem row_two {A : Type*} [Fintype A] (w : A → A → ℕ)
    (hdiag : ∀ a, w a a = 0) (hrow : ∀ b, ∑ a, w b a = Fintype.card A)
    (hupper : ∀ b a, b ≠ a → w b a ≤ 2) (b : A) :
    ∃ a, b ≠ a ∧ w b a = 2 := by
  classical
  by_contra! hn
  have hle (a : A) : w b a ≤ 1 := by
    by_cases he : b = a
    · subst a
      simp [hdiag]
    · have := hn a he
      have := hupper b a he
      omega
  have hlt := sum_lt_sum (s := (univ : Finset A)) (g := fun _ => (1:ℕ))
    (fun a _ => hle a) ⟨b, mem_univ b, by simp [hdiag]⟩
  simp [hrow] at hlt

/-- Choosing a two from every row gives an injection of a finite set into
itself when no column receives two such rows. Its surjectivity supplies
a two in every column. -/
theorem column_two {A : Type*} [Fintype A] (w : A → A → ℕ)
    (hdiag : ∀ a, w a a = 0) (hrow : ∀ b, ∑ a, w b a = Fintype.card A)
    (hupper : ∀ b a, b ≠ a → w b a ≤ 2)
    (huniq : ∀ a b d, w b a = 2 → w d a = 2 → b = d) :
    ∀ a, ∃ b, b ≠ a ∧ w b a = 2 := by
  classical
  choose f hf using row_two w hdiag hrow hupper
  have hinj : Function.Injective f := by
    intro b d h
    exact huniq (f d) b d (h ▸ (hf b).2) (hf d).2
  intro a
  obtain ⟨b,rfl⟩ := Finite.surjective_of_injective hinj a
  exact ⟨b,hf b⟩

end MinwiseSquareCounts

namespace MinwiseSquareRanks

open Finset

abbrev Rows := Fin 1024
abbrev Buckets := Fin 32
abbrev Rankings := Rows → Buckets ≃ Buckets

/-- The bucket a precedes every other member of S. Only live a are counted in the spread. -/
def Earliest (r : Rankings) (i : Rows) (S : Finset Buckets) (a : Buckets) : Prop :=
  ∀ y ∈ S.erase a, r i a < r i y

noncomputable def nWins (r : Rankings) (S : Finset Buckets) (a : Buckets) : ℕ := by
  classical
  exact (univ.filter (fun i => Earliest r i S a)).card

def GapOne (r : Rankings) : Prop :=
  ∀ (S : Finset Buckets) (a b : Buckets), 29 ≤ S.card → a ∈ S → b ∈ S →
    nWins r S a ≤ nWins r S b + 1

theorem wins_cast (r : Rankings) (S : Finset Buckets) (a : Buckets) :
    MinwiseMoments.wins (fun i y => (r i y).val) S a = (nWins r S a : ℝ) := by
  classical
  unfold MinwiseMoments.wins MinwiseMoments.raw MinwiseMoments.event nWins Earliest
  simp only [Fin.val_fin_lt, sum_boole]
  apply congrArg (fun T : Finset Rows => (T.card:ℝ))
  ext i
  simp only [mem_filter, mem_univ, true_and]

theorem gapOne_of_real (r : Rankings)
    (h : ∀ (S : Finset Buckets) (a b : Buckets), 29 ≤ S.card → a ∈ S → b ∈ S →
      |MinwiseMoments.wins (fun i y => (r i y).val) S a -
       MinwiseMoments.wins (fun i y => (r i y).val) S b| ≤ 1) : GapOne r := by
  intro S a b hc ha hb
  have hh := (abs_le.mp (h S a b hc ha hb)).2
  rw [wins_cast, wins_cast] at hh
  exact_mod_cast (show (nWins r S a:ℝ) ≤ (nWins r S b:ℝ)+1 by linarith)

theorem sum_nWins (r : Rankings) (S : Finset Buckets) (hn : S.Nonempty) :
    ∑ a ∈ S, nWins r S a = 1024 := by
  have h := MinwiseMoments.sum_wins (fun i y => (r i y).val)
    (fun i => Fin.val_injective.comp (r i).injective) S hn
  simp only [wins_cast, Fintype.card_fin] at h
  exact_mod_cast h

/-- Both inequalities are strict because the term indexed by a never uses the available
one-unit slack in the comparison with itself. -/
theorem rounding (r : Rankings) (h : GapOne r) (S : Finset Buckets)
    (hc : 29 ≤ S.card) (a : Buckets) (ha : a ∈ S) :
    1024 < S.card*(nWins r S a+1) ∧ S.card*nWins r S a < 1024+S.card := by
  have ht := sum_nWins r S ⟨a,ha⟩
  have h₁ : ∑ b ∈ S, nWins r S b < ∑ _b ∈ S, (nWins r S a+1) :=
    sum_lt_sum (fun b hb => h S b a hc hb ha) ⟨a,ha,Nat.lt_succ_self _⟩
  have h₂ : (∑ _b ∈ S, nWins r S a) < ∑ b ∈ S, (nWins r S b+1) :=
    sum_lt_sum (fun b hb => h S a b hc ha hb) ⟨a,ha,Nat.lt_succ_self _⟩
  simpa [sum_add_distrib, ht] using And.intro h₁ h₂

theorem full_wins (r : Rankings) (h : GapOne r) (a : Buckets) :
    nWins r univ a = 32 := by
  have hh := rounding r h univ (by simp) a (mem_univ a)
  simp at hh
  omega

theorem wins31 (r : Rankings) (h : GapOne r) (S : Finset Buckets) (hc : S.card=31)
    (a : Buckets) (ha : a ∈ S) : 33 ≤ nWins r S a ∧ nWins r S a ≤ 34 := by
  have hh := rounding r h S (by omega) a ha
  rw [hc] at hh
  omega

theorem wins30 (r : Rankings) (h : GapOne r) (S : Finset Buckets) (hc : S.card=30)
    (a : Buckets) (ha : a ∈ S) : 34 ≤ nWins r S a ∧ nWins r S a ≤ 35 := by
  have hh := rounding r h S (by omega) a ha
  rw [hc] at hh
  omega

theorem wins29 (r : Rankings) (h : GapOne r) (S : Finset Buckets) (hc : S.card=29)
    (a : Buckets) (ha : a ∈ S) : 35 ≤ nWins r S a ∧ nWins r S a ≤ 36 := by
  have hh := rounding r h S (by omega) a ha
  rw [hc] at hh
  omega

theorem earliest_full (r : Rankings) (i : Rows) (a : Buckets) :
    Earliest r i univ a ↔ (r i).symm 0 = a := by
  constructor
  · intro he
    by_contra h
    have hh := he ((r i).symm 0) (by simp [h])
    simp at hh
  · rintro rfl y hy
    have hy' := (mem_erase.mp hy).1
    have hne : r i y ≠ 0 := fun h => hy' ((r i).symm_apply_eq.mpr h.symm).symm
    simpa using (Fin.pos_iff_ne_zero.mpr hne)

theorem count_first (r : Rankings) (h : GapOne r) (a : Buckets) :
    (univ.filter (fun i => (r i).symm 0 = a)).card = 32 := by
  classical
  have hh := full_wins r h a
  simpa only [nWins, earliest_full] using hh

end MinwiseSquareRanks

namespace MinwiseSquarePrefix
open Finset MinwiseSquareRanks

private lemma above0 : ∀ z : Fin 32, z ≠ 0 → 0 < z := by decide
private lemma above1 : ∀ z : Fin 32, z ≠ 0 → z ≠ 1 → 1 < z := by decide
private lemma above2 : ∀ z : Fin 32, z ≠ 0 → z ≠ 1 → z ≠ 2 → 2 < z := by decide
private lemma below1 : ∀ z : Fin 32, z < 1 → z = 0 := by decide

private def first (r : Rankings) (i : Rows) := (r i).symm 0
private def second (r : Rankings) (i : Rows) := (r i).symm 1
private def third (r : Rankings) (i : Rows) := (r i).symm 2

private lemma pos_first (r : Rankings) (i : Rows) : r i (first r i) = 0 := (r i).apply_symm_apply 0
private lemma pos_second (r : Rankings) (i : Rows) : r i (second r i) = 1 := (r i).apply_symm_apply 1
private lemma pos_third (r : Rankings) (i : Rows) : r i (third r i) = 2 := (r i).apply_symm_apply 2

private def w (r : Rankings) (b a : Buckets) : ℕ :=
  ∑ i, if first r i = b ∧ second r i = a then 1 else 0

private def base (r : Rankings) (a : Buckets) : ℕ :=
  ∑ i, if first r i = a then 1 else 0

private lemma base_eq (r : Rankings) (a : Buckets) : base r a = nWins r univ a := by
  classical
  unfold nWins base
  rw [card_filter]
  apply sum_congr rfl
  intro i _
  have h : first r i = a ↔ Earliest r i univ a := by
    constructor
    · rintro rfl y hy
      have hne := (mem_erase.mp hy).1
      have hpos := pos_first r i
      have hny : r i y ≠ 0 := fun he => hne ((r i).injective (he.trans hpos.symm))
      rw [hpos]
      exact above0 _ hny
    · intro he
      by_contra hn
      have hz := he (first r i) (by simpa using hn)
      rw [pos_first] at hz
      exact (Fin.not_lt_zero _ hz)
  simp only [h]

private lemma w_row (r : Rankings) (b : Buckets) : ∑ a, w r b a = base r b := by
  unfold w base
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases h : first r i = b <;> simp [h,eq_comm]

private lemma w_diag (r : Rankings) (a : Buckets) : w r a a = 0 := by
  unfold w
  apply sum_eq_zero
  intro i _
  have hn : ¬ (first r i = a ∧ second r i = a) := by
    rintro ⟨h1,h2⟩
    have he := congrArg (r i) (h1.trans h2.symm)
    simp [pos_first,pos_second] at he
  simp [hn]

private lemma delete_one (r : Rankings) (a b : Buckets) (hab : a ≠ b) :
    nWins r (univ.erase b) a = base r a + w r b a := by
  classical
  unfold nWins base w
  rw [card_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have h0 := pos_first r i
  have h1 := pos_second r i
  have eqv : Earliest r i (univ.erase b) a ↔
      first r i = a ∨ (first r i = b ∧ second r i = a) := by
    constructor
    · intro he
      by_cases hf : first r i = a
      · exact Or.inl hf
      right
      have hfb : first r i = b := by
        by_contra hn
        have hh := he (first r i) (by simp [hf,hn])
        rw [h0] at hh
        exact Fin.not_lt_zero _ hh
      refine ⟨hfb,?_⟩
      by_contra hs
      have hsb : second r i ≠ b := by
        intro hx
        have h := congrArg (r i) (hx.trans hfb.symm)
        rw [h1,h0] at h
        exact absurd h (by decide)
      have hh := he (second r i) (by simp [hs,hsb])
      have hna : r i a ≠ 0 := fun hx => hf ((r i).injective (h0.trans hx.symm))
      rw [h1] at hh
      exact hna (below1 _ hh)
    · rintro (hf | ⟨hf,hs⟩) y hy
      · have hya := (mem_erase.mp hy).1
        have hh : r i y ≠ 0 := by
          intro hx
          exact hya (((r i).injective (hx.trans h0.symm)).trans hf)
        rw [← hf,h0]
        exact above0 _ hh
      · have hya := (mem_erase.mp hy).1
        have hyb := (mem_erase.mp (mem_erase.mp hy).2).1
        have hn0 : r i y ≠ 0 := fun hx => hyb (((r i).injective (hx.trans h0.symm)).trans hf)
        have hn1 : r i y ≠ 1 := fun hx => hya (((r i).injective (hx.trans h1.symm)).trans hs)
        rw [← hs,h1]
        exact above1 _ hn0 hn1
  simp only [eqv]
  by_cases hf : first r i = a
  · have hn : first r i ≠ b := by simpa [hf] using hab
    simp [hf,hab]
  · simp [hf]

private lemma prefix_bound (r : Rankings) (a : Buckets) (D : Finset Buckets)
    (ha : a ∉ D) :
    base r a + (∑ b ∈ D, w r b a) +
      (∑ i, if first r i ∈ D ∧ second r i ∈ D ∧ third r i = a then 1 else 0)
      ≤ nWins r (univ \ D) a := by
  classical
  unfold base w nWins
  rw [sum_comm (s := D), ← sum_add_distrib, ← sum_add_distrib,card_filter]
  apply sum_le_sum
  intro i _
  have h0 := pos_first r i
  have h1 := pos_second r i
  have h2 := pos_third r i
  have f₀ (h : first r i = a) : Earliest r i (univ \ D) a := by
    intro y hy
    have hn := (mem_erase.mp hy).1
    have hz : r i y ≠ 0 := fun hx => hn (((r i).injective (hx.trans h0.symm)).trans h)
    rw [← h,h0]
    exact above0 _ hz
  have f₁ (hf : first r i ∈ D) (h : second r i = a) : Earliest r i (univ \ D) a := by
    intro y hy
    have hn := (mem_erase.mp hy).1
    have hd := (mem_sdiff.mp (mem_erase.mp hy).2).2
    have hn0 : r i y ≠ 0 := by
      intro hx
      exact hd (((r i).injective (hx.trans h0.symm)) ▸ hf)
    have hn1 : r i y ≠ 1 := fun hx => hn (((r i).injective (hx.trans h1.symm)).trans h)
    rw [← h,h1]
    exact above1 _ hn0 hn1
  have f₂ (hf : first r i ∈ D) (hs : second r i ∈ D) (h : third r i = a) :
      Earliest r i (univ \ D) a := by
    intro y hy
    have hn := (mem_erase.mp hy).1
    have hd := (mem_sdiff.mp (mem_erase.mp hy).2).2
    have hn0 : r i y ≠ 0 := fun hx => hd (((r i).injective (hx.trans h0.symm)) ▸ hf)
    have hn1 : r i y ≠ 1 := fun hx => hd (((r i).injective (hx.trans h1.symm)) ▸ hs)
    have hn2 : r i y ≠ 2 := fun hx => hn (((r i).injective (hx.trans h2.symm)).trans h)
    rw [← h,h2]
    exact above2 _ hn0 hn1 hn2
  have line : (∑ x ∈ D, if first r i = x ∧ second r i = a then 1 else 0) =
      (if first r i ∈ D ∧ second r i = a then 1 else 0 : ℕ) := by
    by_cases h : second r i = a <;> simp [h,eq_comm]
  rw [line]
  by_cases hf : first r i = a
  · simp [hf,ha,f₀ hf]
  by_cases hs : first r i ∈ D ∧ second r i = a
  · simp [hf,hs,ha,f₁ hs.1 hs.2]
  by_cases ht : first r i ∈ D ∧ second r i ∈ D ∧ third r i = a
  · have hx : second r i ≠ a := fun he => ha (he ▸ ht.2.1)
    simp [hf,hx,ht,f₂ ht.1 ht.2.1 ht.2.2]
  · simp [hf,hs,ht]

theorem square_impossible (r : Rankings) (hg : GapOne r) : False := by
  classical
  have hbase (a : Buckets) : base r a = 32 := (base_eq r a).trans (full_wins r hg a)
  have hrow (b : Buckets) : ∑ a, w r b a = Fintype.card Buckets := (w_row r b).trans (hbase b)
  have hentry (b a : Buckets) (hne : b ≠ a) : 1 ≤ w r b a ∧ w r b a ≤ 2 := by
    have hh := wins31 r hg (univ.erase b) (by simp) a (by simp [hne.symm])
    rw [delete_one r a b hne.symm,hbase] at hh
    omega
  have huniq (a b d : Buckets) (hb : w r b a = 2) (hd : w r d a = 2) : b = d := by
    by_contra hbd
    have hba : b ≠ a := fun hh => by subst b; simp [w_diag] at hb
    have hda : d ≠ a := fun hh => by subst d; simp [w_diag] at hd
    have ha : a ∉ ({b,d} : Finset Buckets) := by simp [hba.symm,hda.symm]
    have hc : (univ \ ({b,d} : Finset Buckets)).card = 30 := by
      rw [card_sdiff_of_subset (subset_univ _),card_pair hbd]
      rfl
    have ht := (wins30 r hg _ hc a (by simp [ha])).2
    have hh := prefix_bound r a {b,d} ha
    simp only [hbase,sum_insert (by simpa using hbd : b ∉ ({d} : Finset Buckets)),sum_singleton,hb,hd] at hh
    omega
  let a := third r 0
  obtain ⟨b,hba,hb⟩ := MinwiseSquareCounts.column_two (w r) (w_diag r) hrow
    (fun d c hn => (hentry d c hn).2) huniq a
  let D : Finset Buckets := {b, first r 0, second r 0}
  have hfs : first r 0 ≠ second r 0 := by
    intro h
    have hh := congrArg (r 0) h
    simp [pos_first,pos_second] at hh
  have haf : a ≠ first r 0 := by
    intro h
    have hh := congrArg (r 0) h
    simp [a,pos_first,pos_third] at hh
  have has : a ≠ second r 0 := by
    intro h
    have hh := congrArg (r 0) h
    simp [a,pos_second,pos_third] at hh
  have ha : a ∉ D := by simp [D,hba.symm,haf,has]
  have hbD : b ∈ D := by simp [D]
  have hlow : 2 ≤ D.card := by
    calc 2 = ({first r 0,second r 0} : Finset Buckets).card := (card_pair hfs).symm
         _ ≤ D.card := card_le_card (subset_insert _ _)
  have hhi : D.card ≤ 3 := card_le_three
  have hsum : D.card < ∑ d ∈ D, w r d a := by
    have he := sum_lt_sum (s := D) (f := fun _ => 1) (g := fun d => w r d a)
      (fun d hd => (hentry d a (fun he => ha (he ▸ hd))).1)
      ⟨b,hbD,by omega⟩
    simpa using he
  let extra (i : Rows) : ℕ := if first r i ∈ D ∧ second r i ∈ D ∧ third r i = a then 1 else 0
  have he0 : extra 0 = 1 := by simp [extra,D,a]
  have hextra : 1 ≤ ∑ i, extra i := he0 ▸ single_le_sum (fun i _ => Nat.zero_le (extra i)) (mem_univ 0)
  have hp := prefix_bound r a D ha
  change base r a + _ + (∑ i, extra i) ≤ _ at hp
  rw [hbase] at hp
  have hc : (univ \ D).card = 32-D.card := by
    rw [card_sdiff_of_subset (subset_univ _)]
    rfl
  have ham : a ∈ univ \ D := by simp [ha]
  rcases (by omega : D.card = 2 ∨ D.card = 3) with h | h
  · have ht := (wins30 r hg _ (by omega : (univ \ D).card = 30) a ham).2
    omega
  · have ht := (wins29 r hg _ (by omega : (univ \ D).card = 29) a ham).2
    omega

end MinwiseSquarePrefix

namespace MinwiseCube

open Finset

variable {A : Type*} [Fintype A] [DecidableEq A]

noncomputable def P (D : Finset A) : ℝ := (1/3:ℝ)^D.card*(2/3:ℝ)^(univ\D).card

noncomputable def mean (f : Finset A → ℝ) : ℝ := ∑ D, P D*f D

def hit (B D : Finset A) : ℝ := if B ⊆ D then 1 else 0

def char (T D : Finset A) : ℝ := ∏ j ∈ T, if j ∈ D then 2 else -1

theorem P_nonneg (D : Finset A) : 0 ≤ P D := by unfold P; positivity

private noncomputable def tensor (f g : A → ℝ) (D : Finset A) : ℝ :=
  ∏ j, if j ∈ D then f j else g j

private theorem tensor_split (f g : A → ℝ) (D : Finset A) :
    tensor f g D = (∏ j ∈ D, f j) * ∏ j ∈ univ\D, g j := by
  simpa [tensor, Finset.piecewise] using (prod_piecewise univ D f g)

private theorem sum_tensor (f g : A → ℝ) : ∑ D, tensor f g D = ∏ j, (f j+g j) := by
  simpa only [tensor_split, powerset_univ] using (Finset.prod_add f g univ).symm

private theorem tensor_mul (f g u v : A → ℝ) (D : Finset A) :
    tensor f g D * tensor u v D = tensor (fun j => f j*u j) (fun j => g j*v j) D := by
  simp only [tensor, ← prod_mul_distrib]
  apply prod_congr rfl; intro j _
  split <;> simp_all

private theorem P_tensor (D : Finset A) :
    P D = tensor (fun _ => 1/3) (fun _ => 2/3) D := by simp only [tensor_split, P, prod_const]

private theorem mean_tensor (f g : A → ℝ) :
    mean (tensor f g) = ∏ j, (1/3*f j + 2/3*g j) := by
  unfold mean
  simp only [P_tensor, tensor_mul, sum_tensor]

private theorem mean_pair (f g u v : A → ℝ) :
    mean (fun D => tensor f g D * tensor u v D) = ∏ j, (1/3*(f j*u j)+2/3*(g j*v j)) := by
  simp only [tensor_mul, mean_tensor]

theorem mass : (∑ D : Finset A, P D) = 1 := by
  simp only [P_tensor, sum_tensor]
  norm_num

private def onT (T : Finset A) (v : ℝ) (j : A) := if j ∈ T then v else 1

private theorem char_tensor (T D : Finset A) :
    char T D = tensor (onT T 2) (onT T (-1)) D := by
  have h (i : A) : (if i ∈ D then onT T 2 i else onT T (-1) i) =
      (if i ∈ T then (if i ∈ D then (2:ℝ) else -1) else 1) := by
    by_cases h : i ∈ T <;> by_cases k : i ∈ D <;> simp [onT,h,k]
  simp [char, tensor, h]

private theorem hit_tensor (B D : Finset A) :
    hit B D = tensor (fun _ => 1) (onT B 0) D := by
  have h (i : A) : (if i ∈ D then (1:ℝ) else onT B 0 i) =
      (if i ∈ B then (if i ∈ D then (1:ℝ) else 0) else 1) := by
    by_cases h : i ∈ B <;> by_cases k : i ∈ D <;> simp [onT,h,k]
  simp only [tensor, h, prod_ite_mem, univ_inter, prod_boole, hit]
  rfl

theorem mean_char_hit (T B : Finset A) :
    mean (fun D => char T D * hit B D) =
      if T ⊆ B then (2/3:ℝ)^T.card*(1/3:ℝ)^(B.card-T.card) else 0 := by
  simp only [char_tensor, hit_tensor, mean_pair, mul_one]
  by_cases hs : T ⊆ B
  · rw [if_pos hs]
    have h (i : A) : 1/3*onT T 2 i + 2/3*(onT T (-1) i*onT B 0 i) =
        onT T (2/3) i * onT (B\T) (1/3) i := by
      by_cases hT : i∈T <;> by_cases hB : i∈B <;> first | exact (hB (hs hT)).elim |
        norm_num [onT,hT,hB]
    simp only [h, prod_mul_distrib]
    simp only [onT, prod_ite_mem, univ_inter, prod_const, card_sdiff_of_subset hs]
  · rw [if_neg hs]
    obtain ⟨i,hi,hn⟩ := not_subset.mp hs
    exact prod_eq_zero (mem_univ i) (by norm_num [onT,hi,hn])

theorem mean_char_char (T U : Finset A) :
    mean (fun D => char T D * char U D) = if T=U then (2:ℝ)^T.card else 0 := by
  simp only [char_tensor, mean_pair]
  by_cases h : T=U
  · subst U
    rw [if_pos rfl]
    have hh (i : A) : 1/3*(onT T 2 i*onT T 2 i)+2/3*(onT T (-1) i*onT T (-1) i) =
        onT T 2 i := by by_cases hi : i∈T <;> norm_num [onT, hi]
    simp only [hh]
    simp only [onT, prod_ite_mem, univ_inter, prod_const]
  · rw [if_neg h]
    by_cases hs : T ⊆ U
    · obtain ⟨i,hi,hn⟩ := not_subset.mp (fun hu : U ⊆ T => h (Subset.antisymm hs hu))
      exact prod_eq_zero (mem_univ i) (by norm_num [onT,hi,hn])
    · obtain ⟨i,hi,hn⟩ := not_subset.mp hs
      exact prod_eq_zero (mem_univ i) (by norm_num [onT,hi,hn])

end MinwiseCube

open Finset

namespace MinwiseBessel

noncomputable def dot {D : Type*} [Fintype D] (P f g : D → ℝ) : ℝ :=
  ∑ d, P d * (f d * g d)

private lemma dot_comm {D : Type*} [Fintype D] (P f g : D → ℝ) :
    dot P f g = dot P g f := by simp only [dot,mul_comm (f _) (g _)]

private lemma dot_sub {D : Type*} [Fintype D] (P f g h : D → ℝ) :
    dot P (fun d => f d-g d) h = dot P f h-dot P g h := by
  simp [dot,sub_mul,mul_sub,sum_sub_distrib]

private lemma dot_expansion {D I : Type*} [Fintype D] (S : Finset I)
    (P g : D → ℝ) (v : I → D → ℝ) (z : I → ℝ) :
    dot P (fun d => ∑ t ∈ S, z t * v t d) g = ∑ t ∈ S, z t * dot P (v t) g := by
  simp only [dot,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro d _
  ring

theorem weighted_bessel {D I : Type*} [Fintype D] (S : Finset I) (P g : D → ℝ)
    (v : I → D → ℝ) (N : I → ℝ) (hP : ∀ d, 0 ≤ P d) (hN : ∀ t ∈ S, 0 < N t)
    (hdiag : ∀ t ∈ S, dot P (v t) (v t) = N t)
    (hoff : ∀ t ∈ S, ∀ u ∈ S, t ≠ u → dot P (v t) (v u) = 0) :
    ∑ t ∈ S, (dot P g (v t))^2 / N t ≤ dot P g g := by
  classical
  let z (t : I) := dot P g (v t)/N t
  let q (d : D) := ∑ t ∈ S, z t*v t d
  have hq (t : I) (ht : t ∈ S) : dot P q (v t) = dot P g (v t) := by
    rw [show dot P q (v t) = _ from dot_expansion S P (v t) v z,sum_eq_single_of_mem t ht]
    · dsimp [z]
      rw [hdiag t ht]
      field_simp [(hN t ht).ne']
    · intro u hu hut
      simp [hoff u hu t ht hut]
  have hcross : dot P q g = ∑ t ∈ S, (dot P g (v t))^2/N t := by
    rw [show dot P q g = _ from dot_expansion S P g v z]
    apply sum_congr rfl
    intro t _
    rw [dot_comm P (v t) g]
    dsimp [z]
    ring
  have hqq : dot P q q = dot P q g := by
    rw [show dot P q q = _ from dot_expansion S P q v z,
      show dot P q g = _ from dot_expansion S P g v z]
    apply sum_congr rfl
    intro t ht
    rw [dot_comm P (v t) q,hq t ht,dot_comm P g (v t)]
  have hpos : 0 ≤ dot P (fun d => g d-q d) (fun d => g d-q d) :=
    sum_nonneg (fun d _ => mul_nonneg (hP d) (mul_self_nonneg _))
  rw [dot_sub,dot_comm P g (fun d => g d-q d),dot_sub,
    dot_comm P q (fun d => g d-q d),dot_sub,hqq] at hpos
  linarith [hcross,dot_comm P g q]

theorem level_energy {D I : Type*} [Fintype D] (S : Finset I) (P g : D → ℝ)
    (v : I → D → ℝ) (k c : I → ℕ) (hP : ∀ d, 0 ≤ P d)
    (hdiag : ∀ t ∈ S, dot P (v t) (v t) = (2:ℝ)^(k t))
    (hoff : ∀ t ∈ S, ∀ u ∈ S, t ≠ u → dot P (v t) (v u) = 0)
    (hcoeff : ∀ t ∈ S, 0 < c t →
      (2/3:ℝ)^(k t)*((c t:ℝ)-1/4) ≤ dot P g (v t)) :
    ∑ t ∈ S, (9/16:ℝ)*(2/9)^(k t)*(c t:ℝ) ≤ dot P g g := by
  apply le_trans _ (weighted_bessel S P g v (fun t => (2:ℝ)^(k t)) hP
    (fun t _ => by positivity) hdiag hoff)
  apply sum_le_sum
  intro t ht
  by_cases hc : c t = 0
  · simpa [hc] using div_nonneg (sq_nonneg (dot P g (v t))) (show 0 ≤ (2:ℝ)^(k t) by positivity)
  have h1 : 1 ≤ (c t:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hc
  have hraw := hcoeff t ht (Nat.pos_of_ne_zero hc)
  have hmul : 3/4*(c t:ℝ) ≤ (c t:ℝ)-1/4 := by linarith
  have hc0 : 0 ≤ (c t:ℝ) := by positivity
  have hsq := mul_self_le_mul_self (show 0 ≤ (2/3:ℝ)^(k t)*(3/4*(c t:ℝ)) by positivity)
    ((mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ (2/3:ℝ)^(k t))).trans hraw)
  have hfac : (2/9:ℝ)^(k t)*2^(k t) = ((2/3:ℝ)^(k t))^2 := by
    rw [← mul_pow,← pow_mul,pow_mul']
    norm_num
  apply (le_div_iff₀ (by positivity)).mpr
  have hc2 : (c t:ℝ) ≤ (c t:ℝ)^2 := by nlinarith [mul_nonneg hc0 (sub_nonneg.mpr h1)]
  calc
    _ = (9/16:ℝ)*((2/3:ℝ)^(k t))^2*(c t:ℝ) := by rw [← hfac]; ring
    _ ≤ (9/16:ℝ)*((2/3:ℝ)^(k t))^2*(c t:ℝ)^2 :=
      mul_le_mul_of_nonneg_left hc2 (by positivity)
    _ ≤ _ := by nlinarith only [hsq]

end MinwiseBessel

open Finset

namespace MinwiseCenter

private noncomputable def mass (j : ℕ) : ℝ := 32 / (Nat.choose 31 j : ℝ)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem center_numeric (d : Fin 32) :
    (1024 : ℚ) / ((32 - d.val : ℕ) : ℚ) =
      ∑ j ∈ range (d.val + 1), (d.val.choose j : ℚ) * (32 / (Nat.choose 31 j : ℚ)) := by
  have allCases : ∀ i : Fin 32,
      (1024 : ℚ) / ((32 - i.val : ℕ) : ℚ) =
      ∑ j ∈ range (i.val + 1), (Nat.fast_choose i.val j : ℚ) * (32 / (Nat.fast_choose 31 j : ℚ)) := by
    decide +kernel
  simpa only [Nat.choose_eq_fast_choose] using allCases d

private theorem center_expansion {A : Type*} [Fintype A] [DecidableEq A]
    (hA : Fintype.card A = 31) (D : Finset A) :
    (1024 : ℝ) / ((32 - D.card : ℕ) : ℝ) =
      ∑ B : Finset A, mass B.card * (if B ⊆ D then 1 else 0) := by
  classical
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter, filter_subset_univ]
  rw [sum_powerset_apply_card mass]
  simp only [nsmul_eq_mul, mass]
  have hd := D.card_le_univ
  rw [hA] at hd
  have he := congrArg ((↑) : ℚ → ℝ) (center_numeric ⟨D.card, by omega⟩)
  push_cast at he
  exact he

private theorem sum_supersets {A : Type*} [Fintype A] [DecidableEq A]
    (T : Finset A) (f : ℕ → ℝ) :
    ∑ B : Finset A, (if T ⊆ B then f B.card else 0) =
      ∑ j ∈ range (Fintype.card A + 1),
        (if T.card ≤ j then ((Fintype.card A-T.card).choose (j-T.card) : ℝ)*f j else 0) := by
  classical
  rw [← powerset_univ, sum_powerset, card_univ]
  refine sum_congr rfl fun j _ => ?_
  have hreplace : ∀ B ∈ (univ : Finset A).powersetCard j,
      (if T ⊆ B then f B.card else 0) = (if T ⊆ B then f j else 0) := by
    intro B hB
    rw [(mem_powersetCard.mp hB).2]
  rw [sum_congr rfl hreplace, ← sum_filter, sum_const, nsmul_eq_mul]
  by_cases h : T.card ≤ j
  · rw [if_pos h, card_filter_powersetCard_subset _ _ _ (subset_univ _) h, card_univ]
  · have he : ((univ : Finset A).powersetCard j).filter (T ⊆ ·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro B hB
      obtain ⟨hBj, hTB⟩ := mem_filter.mp hB
      exact h ((mem_powersetCard.mp hBj).2 ▸ card_le_card hTB)
    simp [he, h]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem coefficient_numeric (k : ℕ) (hk : k = 2 ∨ k = 3) :
    (∑ j ∈ range 32, (if k ≤ j then
      ((31 - k).choose (j - k) : ℚ) * (32 / (Nat.choose 31 j : ℚ) * (1 / 3 : ℚ) ^ (j - k)) else 0)) ≤ 1/4 := by
  rcases hk with rfl | rfl <;> rw [Nat.choose_eq_fast_choose] <;> decide +kernel

theorem center_bound_of_hits {A : Type*} [Fintype A] [DecidableEq A]
    (hA : Fintype.card A = 31) (T : Finset A) (hk : T.card = 2 ∨ T.card = 3)
    (w : Finset A → ℝ)
    (hw : ∀ B, (∑ D : Finset A, w D * (if B ⊆ D then 1 else 0)) =
      if T ⊆ B then (2/3 : ℝ)^T.card * (1/3 : ℝ)^(B.card-T.card) else 0) :
    (∑ D : Finset A, w D * (1024 / ((32-D.card : ℕ) : ℝ))) ≤ (2/3 : ℝ)^T.card / 4 := by
  classical
  simp_rw [center_expansion hA, mul_sum]
  rw [sum_comm]
  have hswap (B : Finset A) :
      (∑ D : Finset A, w D * (mass B.card * (if B ⊆ D then 1 else 0))) =
        (2/3 : ℝ)^T.card * (if T ⊆ B then mass B.card * (1/3 : ℝ)^(B.card-T.card) else 0) := by
    simp_rw [mul_left_comm (w _) (mass B.card)]
    rw [← mul_sum, hw]
    split_ifs <;> ring
  simp_rw [hswap]
  rw [← mul_sum, sum_supersets T (fun j => mass j * (1/3 : ℝ)^(j-T.card)), hA]
  have hcert :
      (∑ j ∈ range (31 + 1), (if T.card ≤ j then
      ((31 - T.card).choose (j - T.card) : ℝ) * (mass j * (1 / 3 : ℝ) ^ (j - T.card)) else 0)) ≤ 1/4 := by
    unfold mass
    have he := (Rat.cast_le (K := ℝ)).mpr (coefficient_numeric T.card hk)
    push_cast [apply_ite] at he
    exact he
  calc
    _ ≤ (2/3 : ℝ)^T.card * (1/4) := by gcongr
    _ = _ := by ring

end MinwiseCenter


namespace MinwiseCenter

theorem mean_char_center {A : Type*} [Fintype A] [DecidableEq A]
    (hA : Fintype.card A = 31) (T : Finset A) (hk : T.card = 2 ∨ T.card = 3) :
    MinwiseCube.mean (fun D => MinwiseCube.char T D * (1024 / ((32-D.card : ℕ) : ℝ))) ≤
      (2/3 : ℝ)^T.card / 4 := by
  let w (D : Finset A) := MinwiseCube.P D * MinwiseCube.char T D
  have hw (B : Finset A) := MinwiseCube.mean_char_hit T B
  have h := center_bound_of_hits hA T hk w fun B => by
    simpa only [w, mul_assoc, MinwiseCube.mean, MinwiseCube.hit] using hw B
  simpa only [w, mul_assoc, MinwiseCube.mean] using h

end MinwiseCenter

namespace MinwisePivot
open Finset MinwiseCube
abbrev Bucket := Fin 32
abbrev Row := Fin 1024
abbrev Family := Row → Bucket ≃ Bucket
abbrev Other (a : Bucket) := {b : Bucket // b ≠ a}

theorem card_other (a : Bucket) : Fintype.card (Other a) = 31 := by
  simp [Other]

def deleted {a : Bucket} (D : Finset (Other a)) : Finset Bucket :=
  D.map (Function.Embedding.subtype _)

def pred (r : Family) (a : Bucket) (i : Row) : Finset (Other a) :=
  univ.filter (fun b => r i b.val < r i a)

def count (r : Family) (a : Bucket) (T : Finset (Other a)) : ℕ :=
  (univ.filter (fun i => pred r a i = T)).card

noncomputable def load (r : Family) (a : Bucket) (D : Finset (Other a)) : ℝ :=
  ∑ i, hit (pred r a i) D

private lemma no_pivot {a : Bucket} (D : Finset (Other a)) : a ∉ deleted D :=
  D.notMem_map_subtype_of_not_property (by simp)

theorem load_wins (r : Family) (a : Bucket) (D : Finset (Other a)) :
    load r a D = MinwiseMoments.wins (fun i y => (r i y).val) (univ \ deleted D) a := by
  classical
  unfold load MinwiseMoments.wins MinwiseMoments.raw
  apply sum_congr rfl
  intro i _
  unfold hit MinwiseMoments.event
  suffices he : pred r a i ⊆ D ↔
      ∀ b ∈ (univ \ deleted D).erase a, (r i a).val < (r i b).val by
    by_cases h : pred r a i ⊆ D
    · rw [if_pos h, if_pos (he.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (he.mpr h'))]
  constructor
  · intro hs b hb
    have ha := (mem_erase.mp hb).1
    have hD := (mem_sdiff.mp (mem_erase.mp hb).2).2
    by_contra! h
    have hlt : r i b < r i a := lt_of_le_of_ne (by exact h) (fun hc => ha ((r i).injective hc))
    have hh : (⟨b,ha⟩ : Other a) ∈ D := hs (by simpa [pred] using hlt)
    exact hD (mem_map.mpr ⟨_,hh,rfl⟩)
  · intro he b hb
    have hh : r i b.val < r i a := by simpa [pred] using hb
    by_contra h
    have hout : b.val ∉ deleted D := by simpa [deleted,b.property] using h
    exact (not_lt_of_ge (le_of_lt hh)) (he b.val (by simp [b.property,hout]))

theorem pred_card (r : Family) (i : Row) (a : Bucket) : (pred r a i).card = (r i a).val := by
  classical
  have he : (pred r a i).card = (Iio (r i a)).card := by
    apply card_bij (fun b _ => (r i) b.val)
    · intro b hb
      simpa [pred] using hb
    · intro b _ c _ h
      exact Subtype.ext ((r i).injective h)
    · intro b hb
      have hh : b < r i a := mem_Iio.mp hb
      have hn : (r i).symm b ≠ a := by
        intro eq
        have H := congrArg (r i) eq
        simp only [Equiv.apply_symm_apply] at H
        exact hh.ne H
      exact ⟨⟨(r i).symm b,hn⟩,by simpa [pred] using hh,(r i).apply_symm_apply b⟩
  simpa using he

theorem total_count (r : Family) (k : Fin 32) :
    ∑ a, (∑ T ∈ (univ : Finset (Other a)).powersetCard k.val, count r a T) = 1024 := by
  classical
  have hrow (a : Bucket) : (∑ T ∈ (univ : Finset (Other a)).powersetCard k.val, count r a T)
      = ∑ i : Row, if r i a = k then 1 else 0 := by
    simp only [count,card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simp [eq_comm,mem_powersetCard,pred_card,Fin.ext_iff]
  simp_rw [hrow]
  rw [sum_comm]
  have hw (i : Row) : (∑ a, if r i a = k then 1 else 0 : ℕ) = 1 := by
    have he (a : Bucket) : r i a = k ↔ a = (r i).symm k := (r i).eq_symm_apply.symm
    simp [he]
  simp [hw]

private theorem variance_bound {A : Type*} (S : Finset A) (x : A → ℝ) (m : ℝ)
    (hs : ∑ a ∈ S, x a = S.card*m)
    (hg : ∀ a ∈ S, ∀ b ∈ S, |x a - x b| ≤ 2) :
    ∑ a ∈ S, (x a - m)^2 ≤ (S.card : ℝ) := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨v,hv,hmin⟩ := S.exists_min_image x hne
    let c := x v+1
    have hmax (a) (ha : a ∈ S) : (x a - c)^2 ≤ 1 := by
      have h₁ := hmin a ha
      have h₂ := (abs_le.mp (hg a ha v hv)).2
      dsimp [c]
      nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ x v+2-x a by linarith)]
    have he (a : A) : (x a-c)^2 = (x a-m)^2 + 2*(m-c)*x a + (c^2-m^2) := by ring
    have hx : ∑ a ∈ S, (x a - c)^2 ≤ (S.card:ℝ) := by
      simpa using sum_le_sum hmax
    simp only [he,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,hs] at hx
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) S.card) (sq_nonneg (m-c))]
  · simp [not_nonempty_iff_eq_empty.mp hne]

private theorem weight_omit {a : Bucket} (D : Finset (Other a)) :
    (2/3:ℝ)*P D = P (deleted D) := by
  have hc : D.card ≤ 31 := by simpa [card_other] using card_le_univ D
  have he : 32-D.card = (31-D.card)+1 := by omega
  simp only [P,deleted,card_sdiff_of_subset (subset_univ _),card_univ,card_other,
    Fintype.card_fin,card_map,he,pow_succ]
  ring

private theorem change_pivot (a : Bucket) (f : Finset Bucket → ℝ) :
    (2/3:ℝ)*mean (fun D : Finset (Other a) => f (deleted D)) =
      ∑ D : Finset Bucket, if a ∉ D then P D * f D else 0 := by
  classical
  unfold mean
  rw [mul_sum,← sum_filter]
  apply sum_bij (fun D _ => deleted D)
  · intro D _
    simp [no_pivot]
  · intro D _ E _ hh
    exact map_injective _ hh
  · intro D hD
    have hn : a ∉ D := (mem_filter.mp hD).2
    refine ⟨D.subtype (fun b => b ≠ a),mem_univ _,?_⟩
    exact subtype_map_of_mem (fun b hb h => hn (h ▸ hb))
  · intro D _
    rw [← mul_assoc,weight_omit]

theorem upper (r : Family)
    (hg : ∀ (S : Finset Bucket) (a b : Bucket), a ∈ S → b ∈ S →
      |MinwiseMoments.wins (fun i y => (r i y).val) S a -
       MinwiseMoments.wins (fun i y => (r i y).val) S b| ≤ 2) :
    ∑ a : Bucket, mean (fun D : Finset (Other a) =>
      (load r a D - 1024 / ((32-D.card : ℕ) : ℝ))^2) ≤ 32 := by
  classical
  let f (a : Bucket) (D : Finset Bucket) : ℝ :=
    (MinwiseMoments.wins (fun i y => (r i y).val) (univ \ D) a -
      1024/(((univ \ D).card:ℕ):ℝ))^2
  have loc (a : Bucket) (D : Finset (Other a)) :
      (load r a D - 1024/((32-D.card:ℕ):ℝ))^2 = f a (deleted D) := by
    simp [f,load_wins,card_sdiff_of_subset,deleted]
  simp_rw [loc]
  have hp (D : Finset Bucket) :
      (∑ a, if a ∉ D then P D*f a D else 0) ≤ ∑ a : Bucket, if a ∉ D then P D*1 else 0 := by
    let S : Finset Bucket := univ \ D
    by_cases hS : S.Nonempty
    · let x := MinwiseMoments.wins (fun i y => (r i y).val) S
      have hsum := MinwiseMoments.sum_wins (fun i y => (r i y).val)
        (fun i => Fin.val_injective.comp (r i).injective) S hS
      have hn : (S.card:ℝ) ≠ 0 := by exact_mod_cast ne_of_gt (card_pos.mpr hS)
      have hs : ∑ a ∈ S, x a = S.card*(1024/(S.card:ℝ)) := by
        change (∑ a ∈ S, MinwiseMoments.wins _ S a) = _
        rw [hsum,Fintype.card_fin]
        field_simp
        norm_num
      have hvar := variance_bound S x _ hs (fun a ha b hb => hg S a b ha hb)
      have hh := mul_le_mul_of_nonneg_left hvar (P_nonneg D)
      have hfilter : univ.filter (fun a => a ∉ D) = S := by ext; simp [S]
      rw [← sum_filter, ← sum_filter, hfilter, ← mul_sum, ← mul_sum]
      simpa only [x,f,S,sum_const,nsmul_eq_mul,mul_one] using hh
    · have hD : ∀ a : Bucket, a ∈ D := by
        intro a
        by_contra ha
        exact hS ⟨a,by simpa [S] using ha⟩
      simp [hD]
  have hglobal := sum_le_sum (s := (univ : Finset (Finset Bucket))) (fun D _ => hp D)
  rw [sum_comm,sum_comm (f := fun D a => if a ∉ D then P D*1 else 0)] at hglobal
  simp_rw [← change_pivot] at hglobal
  have hone (a : Bucket) : mean (fun _ : Finset (Other a) => (1:ℝ)) = 1 := by
    simpa [mean] using (mass (A := Other a))
  simp only [hone,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hglobal
  linarith [show (∑ a : Bucket, (2/3:ℝ)*mean (fun D : Finset (Other a) => f a (deleted D))) =
    (2/3) * ∑ a : Bucket, mean (fun D : Finset (Other a) => f a (deleted D)) by rw [mul_sum]]
end MinwisePivot

namespace MinwisePivot

open Finset MinwiseCube

private theorem coefficient_load (r : Family) (a : Bucket) (T : Finset (Other a)) :
    (2/3:ℝ)^T.card*(count r a T:ℝ) ≤ mean (fun D => char T D * load r a D) := by
  classical
  unfold load
  simp only [mean,mul_sum]
  rw [sum_comm]
  have H (i : Row) : (if pred r a i = T then (2/3:ℝ)^T.card else 0) ≤
      ∑ D, P D*(char T D*hit (pred r a i) D) := by
    change _ ≤ mean (fun D => char T D*hit (pred r a i) D)
    rw [mean_char_hit]
    by_cases h : pred r a i = T
    · simp [h]
    · rw [if_neg h]
      split <;> positivity
  have he := sum_le_sum (s := univ) (fun i _ => H i)
  simpa only [count,← sum_filter,sum_const,nsmul_eq_mul,mul_comm ((2/3:ℝ)^T.card)] using he

private def levelRows (r : Family) (a : Bucket) (k : ℕ) : ℕ :=
  ∑ T ∈ (univ : Finset (Other a)).powersetCard k, count r a T

private theorem energy_at (r : Family) (a : Bucket) :
    (1/36:ℝ)*(levelRows r a 2:ℝ)+(1/162:ℝ)*(levelRows r a 3:ℝ) ≤
      mean (fun D : Finset (Other a) => (load r a D - 1024 / ((32-D.card:ℕ):ℝ))^2) := by
  classical
  let g (D : Finset (Other a)) := load r a D - 1024 / ((32-D.card:ℕ):ℝ)
  let L (k : ℕ) := (univ : Finset (Other a)).powersetCard k
  have hlevel (T : Finset (Other a)) (h : T ∈ L 2 ∪ L 3) : T.card = 2 ∨ T.card = 3 := by
    simpa [L] using h
  have hcoeff (T : Finset (Other a)) (ht : T ∈ L 2 ∪ L 3) (_ : 0 < count r a T) :
      (2/3:ℝ)^T.card*((count r a T:ℝ)-1/4) ≤ MinwiseBessel.dot P g (char T) := by
    have hl := coefficient_load r a T
    have hc := MinwiseCenter.mean_char_center (card_other a) T (hlevel T ht)
    have he : MinwiseBessel.dot P g (char T) =
        mean (fun D => char T D*load r a D) -
        mean (fun D => char T D*(1024/((32-D.card:ℕ):ℝ))) := by
      unfold MinwiseBessel.dot mean
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun D _ => by dsimp [g]; ring
    rw [he]
    linarith
  have hbound := MinwiseBessel.level_energy (L 2 ∪ L 3) P g char Finset.card (count r a)
    P_nonneg (fun T _ => by simpa [MinwiseBessel.dot,mean] using mean_char_char T T)
    (fun T _ U _ h => by simpa [MinwiseBessel.dot,mean,h] using mean_char_char T U)
    hcoeff
  have hd : Disjoint (L 2) (L 3) := by
    apply disjoint_left.mpr
    intro T h2 h3
    have := (mem_powersetCard.mp h2).2
    have := (mem_powersetCard.mp h3).2
    omega
  have hsum (k : ℕ) : (∑ T ∈ L k, (9/16:ℝ)*(2/9)^T.card*(count r a T:ℝ)) =
      ((9/16:ℝ)*(2/9)^k)*(levelRows r a k:ℝ) := by
    simp only [levelRows,Nat.cast_sum,mul_sum,L]
    exact sum_congr rfl (fun T ht => by rw [(mem_powersetCard.mp ht).2])
  rw [sum_union hd,hsum,hsum] at hbound
  norm_num at hbound
  simpa only [MinwiseBessel.dot,mean,g,sq] using hbound

theorem lower_numeric (r : Family) :
    (2816/81:ℝ) ≤ ∑ a : Bucket, mean (fun D : Finset (Other a) =>
      (load r a D - 1024 / ((32-D.card:ℕ):ℝ))^2) := by
  have h := sum_le_sum (s := univ) (fun a _ => energy_at r a)
  have h2 : (∑ a, (levelRows r a 2:ℝ)) = 1024 := by
    exact_mod_cast (total_count r (2:Fin 32))
  have h3 : (∑ a, (levelRows r a 3:ℝ)) = 1024 := by
    exact_mod_cast (total_count r (3:Fin 32))
  rw [sum_add_distrib,← mul_sum,← mul_sum,h2,h3] at h
  linarith

theorem lower (r : Family) :
    (32:ℝ) < ∑ a : Bucket, mean (fun D : Finset (Other a) =>
      (load r a D - 1024 / ((32-D.card:ℕ):ℝ))^2) :=
  lt_of_lt_of_le (by norm_num) (lower_numeric r)

end MinwisePivot

namespace MinwiseConstruct

abbrev Row (n : ℕ) := Equiv.Perm (Fin n)
abbrev Family (n m : ℕ) := Fin m → Row n
abbrev Profile (n : ℕ) := Finset (Fin n) → Fin n → ℕ

def unitRow {n} (r : Row n) : Profile n := fun S a =>
  if ∀ b ∈ S.erase a, r a < r b then 1 else 0

def profile {n m} (r : Family n m) : Profile n := ∑ i, unitRow (r i)

theorem profile_cons {n m} (p : Row n) (r : Family n m) :
    profile (Fin.cons p r) = unitRow p + profile r := by simp [profile, Fin.sum_univ_succ]

structure Entry (n m : ℕ) where
  counts : Profile n
  rows : Family n m
  valid : profile rows = counts

private def prepend {n m} (p : Row n) (e : Entry n m) : Entry n (m+1) :=
  ⟨unitRow p + e.counts, Fin.cons p e.rows, by rw [profile_cons, e.valid]⟩

/-- Keep one witness per count profile. -/
private def keep {α β} [DecidableEq β] (key : α → β) : List α → List α
  | [] => []
  | x :: xs => if key x ∈ xs.map key then keep key xs else x :: keep key xs

private theorem keys_keep {α β} [DecidableEq β] (key : α → β) (xs : List α) :
    (keep key xs).map key = (xs.map key).dedup := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : key x ∈ xs.map key <;> simp [keep, h, ih, List.dedup_cons_of_mem,
      List.dedup_cons_of_notMem]

private abbrev rowOrder (n : ℕ) : LinearOrder (Row n) :=
  LinearOrder.lift' (fun r : Row n => List.ofFn (fun j => r j)) fun _ _ h =>
    Equiv.ext (congrFun (List.ofFn_injective h))

private def orders (n : ℕ) : List (Row n) :=
  letI := rowOrder n
  (Finset.univ : Finset (Row n)).sort

private theorem mem_orders {n} (p : Row n) : p ∈ orders n := by
  unfold orders
  simp

def states (n : ℕ) : (m : ℕ) → List (Entry n m)
  | 0 => [⟨0, Fin.elim0, by simp [profile]⟩]
  | m+1 => keep Entry.counts ((orders n).flatMap fun p => (states n m).map (prepend p))

theorem mem_states {n m} (z : Profile n) :
    z ∈ (states n m).map Entry.counts ↔ ∃ r : Family n m, profile r = z := by
  constructor
  · intro h
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp h
    exact ⟨e.rows, e.valid⟩
  · rintro ⟨r, rfl⟩
    induction m with
    | zero => simp [states, profile]
    | succ m ih =>
      obtain ⟨e, he, heq⟩ := List.mem_map.mp (ih (Fin.tail r))
      rw [states, keys_keep, List.mem_dedup]
      refine List.mem_map.mpr ⟨prepend (r 0) e, ?_, ?_⟩
      · exact List.mem_flatMap.mpr ⟨r 0, mem_orders _, List.mem_map.mpr ⟨e, he, rfl⟩⟩
      · simp only [prepend, heq, ← profile_cons, Fin.cons_self_tail]

abbrev Good {n} (g : ℕ) (z : Profile n) : Prop :=
  ∀ S : Finset (Fin n), ∀ a ∈ S, ∀ b ∈ S, z S a ≤ z S b + g

def solve (n m g : ℕ) : Option (Entry n m) :=
  (states n m).find? fun e => decide (Good g e.counts)

theorem solve_spec (n m g : ℕ) :
    (solve n m g).isSome ↔ ∃ r : Family n m, Good g (profile r) := by
  simp only [solve, List.find?_isSome, decide_eq_true_eq]
  constructor
  · rintro ⟨e, _, h⟩
    exact ⟨e.rows, e.valid.symm ▸ h⟩
  · rintro ⟨r, h⟩
    obtain ⟨e, he, hp⟩ := List.mem_map.mp ((mem_states (profile r)).mpr ⟨r,rfl⟩)
    exact ⟨e, he, hp ▸ h⟩

theorem solve_sound {n m g} {e : Entry n m} (h : solve n m g = some e) :
    Good g (profile e.rows) := by
  rw [e.valid]
  exact of_decide_eq_true (List.find?_some (p := fun e : Entry n m => decide (Good g e.counts)) h)

theorem wins_eq {n m} (r : Family n m) (S : Finset (Fin n)) (a : Fin n) :
    (profile r S a : ℝ) =
      ∑ i, if ∀ b ∈ S.erase a, (r i a).val < (r i b).val then (1 : ℝ) else 0 := by
  simp only [profile, Finset.sum_apply, unitRow, Nat.cast_sum, Fin.lt_def, apply_ite,
    Nat.cast_one, Nat.cast_zero]

theorem good_iff_spread {n m g} (r : Family n m) :
    Good g (profile r) ↔ ∀ (S : Finset (Fin n)) (a b : Fin n), a ∈ S → b ∈ S →
      |(profile r S a : ℝ) - profile r S b| ≤ g := by
  constructor
  · intro h S a b ha hb
    rw [abs_le]
    have h₁ : (profile r S a : ℝ) ≤ profile r S b + g := by exact_mod_cast h S a ha b hb
    have h₂ : (profile r S b : ℝ) ≤ profile r S a + g := by exact_mod_cast h S b hb a ha
    constructor <;> linarith
  · intro h S a ha b hb
    have := (abs_le.mp (h S a b ha hb)).2
    exact_mod_cast (sub_le_iff_le_add.mp this).trans_eq (add_comm _ _)

end MinwiseConstruct

open OMA.S_mo_110769 in
theorem OMA.solution : type_of% @OMA.S_mo_110769.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · let build (n m g : ℕ) : Option (Fin m → Equiv.Perm (Fin n)) :=
      (MinwiseConstruct.solve n m g).map MinwiseConstruct.Entry.rows
    refine ⟨build,?_⟩
    intro n m g
    have eqv (r : MinwiseConstruct.Family n m) :
        MinwiseConstruct.Good g (MinwiseConstruct.profile r) ↔
        balanced (fun i a => (r i a).val) g := by
      rw [MinwiseConstruct.good_iff_spread]
      have hw (S : Finset (Fin n)) (a : Fin n) :
          (MinwiseConstruct.profile r S a : ℝ) = wins (fun i y => (r i y).val) S a := by
        rw [MinwiseConstruct.wins_eq]
        unfold wins
        apply Finset.sum_congr rfl
        intro i _
        simp
      simp only [balanced,hw]
    constructor
    · simp only [build,Option.isSome_map,MinwiseConstruct.solve_spec,eqv]
    · intro r hr
      obtain ⟨e,he,hrows⟩ := Option.map_eq_some_iff.mp hr
      subst r
      exact (eqv _).mp (MinwiseConstruct.solve_sound he)
  · intro r
    constructor
    · unfold violation
      by_contra! h
      have hu := MinwisePivot.upper r (fun S a b ha hb =>
        h S (Finset.card_pos.mpr ⟨a,ha⟩) a ha b hb)
      exact (not_lt_of_ge hu) (MinwisePivot.lower r)
    · unfold violation
      by_contra! h
      exact MinwiseSquarePrefix.square_impossible r
        (MinwiseSquareRanks.gapOne_of_real r (fun S a b hc ha hb => h S hc a ha b hb))
  · intro b t m hm hD r g hg
    exact MinwiseGeneral.permutation_spread_lower hm hD r g hg
  · intro r
    exact MinwiseExactRank.violation_32_840 (fun i a => (r i a).val)
      (fun i => Fin.val_injective.comp (r i).injective)
  · intro n S a b ha hb
    exact MinwiseReverse.two_rows S a b ha hb
