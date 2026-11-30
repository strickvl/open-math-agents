import OMAStatements.S_mo_401213

namespace OMA.S_mo_401213

noncomputable section

open Finset
namespace FlagWeyl




abbrev Marking (r : ℕ) := (I : Interval r) → ↥(cells I)

def lengthProduct (r : ℕ) : ℕ := ∏ I : Interval r, (cells I).card



def multiplicity {r : ℕ} (f : Marking r) (i : Fin r) :=
  (univ.filter (fun I => (f I).val = i)).card

def coverBound {r : ℕ} (i : Fin r) := (i.val + 1)*(r-i.val)

theorem interval_length {r : ℕ} (I : Interval r) :
    (cells I).card = I.val.2.val + 1 - I.val.1.val := Fin.card_Icc _ _

private def coveringEquiv {r : ℕ} (i : Fin r) :
    {I : Interval r // i ∈ cells I} ≃ Fin (i.val + 1) × Fin (r-i.val) where
  toFun I := (⟨I.1.1.1.val, by have hh := (mem_Icc.mp I.2).1; omega⟩,
    ⟨I.1.1.2.val - i.val, by have hh := I.1.1.2.isLt; omega⟩)
  invFun p :=
    ⟨⟨(⟨p.1.val, by have := p.1.isLt; have := i.isLt; omega⟩,
        ⟨i.val+p.2.val, by have := p.2.isLt; have := i.isLt; omega⟩),
      by change p.1.val ≤ i.val + p.2.val; have := p.1.isLt; omega⟩,
      mem_Icc.mpr ⟨by change p.1.val ≤ i.val; have := p.1.isLt; omega,
        by change i.val ≤ i.val + p.2.val; omega⟩⟩
  left_inv I := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Fin.ext
      change i.val + (I.1.1.2.val - i.val) = I.1.1.2.val
      have hh := (mem_Icc.mp I.2).2
      exact Nat.add_sub_of_le hh
  right_inv p := by
    apply Prod.ext
    · rfl
    · apply Fin.ext
      simp

theorem covering_count {r : ℕ} (i : Fin r) :
    (univ.filter (fun I : Interval r => i ∈ cells I)).card = coverBound i := by
  simpa [Fintype.card_subtype, coverBound] using Fintype.card_congr (coveringEquiv i)

theorem multiplicity_le {r : ℕ} (f : Marking r) (i : Fin r) :
    multiplicity f i ≤ coverBound i := by
  rw [← covering_count]
  apply card_le_card
  intro I h
  obtain ⟨_, hi⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_univ _, hi ▸ (f I).property⟩

theorem weyl_markings {r : ℕ} (m : Fin r → ℕ) :
    weyl m = (∑ f : Marking r, ∏ i : Fin r, (m i + 1 : ℚ) ^ multiplicity f i) /
      (lengthProduct r : ℚ) := by
  classical
  rw [weyl, Finset.prod_div_distrib]
  simp only [lengthProduct, Nat.cast_prod]
  congr 1
  calc
    _ = ∏ I : Interval r, ∑ j : ↥(cells I), (m j.val + 1 : ℚ) := by
      apply prod_congr rfl
      intro I _
      rw [sum_add_distrib]
      simp
      exact (sum_attach (cells I) (fun i => (m i : ℚ))).symm
    _ = _ := by
      rw [Fintype.prod_sum]
      apply sum_congr rfl
      intro f _
      simpa [multiplicity] using
        (Finset.prod_fiberwise' (univ : Finset (Interval r)) (fun I => (f I).val)
          (fun i => (m i + 1 : ℚ))).symm


def History : ℕ → Type
  | 0 => Unit
  | k+1 => History k × Bool

instance histFintype : (k : ℕ) → Fintype (History k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k+1 =>
    letI := histFintype k
    inferInstanceAs (Fintype (History k × Bool))

def used : {k : ℕ} → History k → ℕ
  | 0, _ => 0
  | _+1, h => used h.1 + if h.2 then 1 else 0

def ways : {k : ℕ} → History k → ℕ
  | 0, _ => 1
  | _+1, h => ways h.1 * (used h.1 + 1)

theorem used_le : ∀ {k} (h : History k), used h ≤ k
  | 0, _ => le_rfl
  | k+1, ⟨h, b⟩ => by cases b <;> simp [used] <;> have := used_le h <;> omega

private theorem choose_step (m b : ℕ) :
    (b+1)*m.choose b + (b+1)*m.choose (b+1) = (m+1)*m.choose b := by
  rw [Nat.add_one_mul_choose_eq, Nat.choose_succ_succ]
  ring

theorem history_count (k m : ℕ) :
    (∑ h : History k, ways h * m.choose (used h)) = (m+1)^k := by
  induction k with
  | zero => change (∑ _ : Unit, 1*m.choose 0) = _; simp
  | succ k ih =>
    change (∑ h : History k × Bool, (ways h.1*(used h.1+1)) *
      m.choose (used h.1 + if h.2 then 1 else 0)) = _
    rw [Fintype.sum_prod_type, pow_succ, ← ih, sum_mul]
    apply sum_congr rfl
    intro h _
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, mul_assoc]
    have hh := choose_step m (used h)
    nlinarith [congrArg (fun v => ways h*v) hh]


def factor (M k : ℕ) : Polynomial ℚ :=
  ∑ h : History k, Polynomial.C (ways h : ℚ) * Polynomial.X ^ used h *
    (1 - Polynomial.X) ^ (M - used h)

def reciprocal (M : ℕ) : PowerSeries ℚ := PowerSeries.invOneSubPow ℚ (M+1)

private theorem unshift (M b : ℕ) (hb : b ≤ M) :
    (1 - PowerSeries.X : PowerSeries ℚ)^(M-b) * reciprocal M = reciprocal b := by
  let u := PowerSeries.invOneSubPow ℚ (M-b)
  have eq : reciprocal M = (u : PowerSeries ℚ) * reciprocal b := by
    change (PowerSeries.invOneSubPow ℚ (M+1)).val = _
    have hx : M+1 = (M-b) + (b+1) := by omega
    rw [hx, PowerSeries.invOneSubPow_add]
    rfl
  rw [eq, ← mul_assoc]
  have hu : (1-PowerSeries.X : PowerSeries ℚ)^(M-b) * (u : PowerSeries ℚ) = 1 := by
    rw [← PowerSeries.invOneSubPow_inv_eq_one_sub_pow]
    exact u.inv_val
  rw [hu, one_mul]

private theorem binomial_coeff (b m : ℕ) :
    PowerSeries.coeff m (PowerSeries.X^b * reciprocal b) = (m.choose b : ℚ) := by
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases h : b ≤ m
  · rw [if_pos h, reciprocal, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
      PowerSeries.coeff_mk, Nat.add_sub_of_le h]
  · rw [if_neg h, Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem factor_coeff (M k m : ℕ) (hk : k ≤ M) :
    PowerSeries.coeff m ((factor M k : PowerSeries ℚ)*reciprocal M) = (m+1 : ℚ)^k := by
  classical
  have hsum := history_count k m
  have H : (∑ h : History k, (ways h : ℚ) * (m.choose (used h) : ℚ)) = (m+1 : ℚ)^k := by
    exact_mod_cast hsum
  rw [← H]
  have cast_sum (s : Finset (History k)) (f : History k → Polynomial ℚ) :
      ((∑ h ∈ s, f h : Polynomial ℚ) : PowerSeries ℚ) = ∑ h ∈ s, (f h : PowerSeries ℚ) :=
    map_sum (Polynomial.coeToPowerSeries.ringHom (R := ℚ)) f s
  simp only [factor, cast_sum, sum_mul, map_sum]
  apply sum_congr rfl
  intro h _
  simp only [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X,
    Polynomial.coe_sub, Polynomial.coe_one, mul_assoc]
  rw [unshift M (used h) ((used_le h).trans hk), PowerSeries.coeff_C_mul, binomial_coeff]


theorem common_denominator {r : ℕ} (m : Fin r → ℕ) :
    weyl m =
      (∑ f : Marking r, ∏ i : Fin r, PowerSeries.coeff (m i)
        ((factor (coverBound i) (multiplicity f i) : PowerSeries ℚ) * reciprocal (coverBound i)))
      / (lengthProduct r : ℚ) := by
  simpa only [factor_coeff _ _ _ (multiplicity_le _ _)] using weyl_markings m

theorem factor_degree (M k : ℕ) (hk : k ≤ M) : (factor M k).natDegree ≤ M := by
  unfold factor
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro h _
  have h1 : (1 - Polynomial.X : Polynomial ℚ).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le ..).trans (by simp)
  have h2 : (((1-Polynomial.X : Polynomial ℚ)^(M-used h)).natDegree) ≤ M-used h := by
    calc
      _ ≤ (M-used h)*(1-Polynomial.X : Polynomial ℚ).natDegree := Polynomial.natDegree_pow_le
      _ ≤ _ := (Nat.mul_le_mul_left _ h1).trans (by simp)
  calc
    _ ≤ (Polynomial.C (ways h : ℚ)*Polynomial.X^used h).natDegree +
        ((1-Polynomial.X : Polynomial ℚ)^(M-used h)).natDegree := Polynomial.natDegree_mul_le
    _ ≤ used h + (M-used h) := Nat.add_le_add
          ((Polynomial.natDegree_C_mul_le ..).trans (by simp)) h2
    _ = M := Nat.add_sub_of_le ((used_le h).trans hk)

private theorem coeff_one_sub (q a : ℕ) :
    ((1 - Polynomial.X : Polynomial ℚ)^q).coeff a = (-1:ℚ)^a * q.choose a := by
  have hbase : (1-Polynomial.X : Polynomial ℚ) =
      Polynomial.C (-1) * (Polynomial.X + Polynomial.C (-1)) := by simp; ring
  rw [hbase, mul_pow, ← Polynomial.C_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
  by_cases h : a ≤ q
  · have e : (-1:ℚ)^q * (-1)^(q-a) = (-1)^a := by
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_sub_cancel_left, pow_add, mul_assoc, ← mul_pow]
      norm_num
    rw [← mul_assoc, e]
  · simp [Nat.choose_eq_zero_of_lt (by omega : q < a)]

theorem signed_factor_coeff (M k a : ℕ) :
    (factor M k).coeff a = ∑ h : History k, (ways h : ℚ) *
      (if used h ≤ a then (-1:ℚ)^(a-used h) * (M-used h).choose (a-used h) else 0) := by
  unfold factor
  rw [Polynomial.finsetSum_coeff]
  apply sum_congr rfl
  intro h _
  simp [mul_assoc, Polynomial.coeff_X_pow_mul', coeff_one_sub]


def numeratorCoeff {r : ℕ} (a : Fin r → ℕ) : ℚ :=
  (∑ f : Marking r, ∏ i, (factor (coverBound i) (multiplicity f i)).coeff (a i)) /
    (lengthProduct r : ℚ)

theorem numeratorCoeff_outside {r : ℕ} (a : Fin r → ℕ) (i : Fin r)
    (hi : coverBound i < a i) : numeratorCoeff a = 0 := by
  unfold numeratorCoeff
  have h0 (f : Marking r) :
      (factor (coverBound i) (multiplicity f i)).coeff (a i) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt ((factor_degree _ _ (multiplicity_le f i)).trans_lt hi)
  have H : (∑ f : Marking r, ∏ j, (factor (coverBound j) (multiplicity f j)).coeff (a j)) = 0 :=
    sum_eq_zero fun f _ => prod_eq_zero (mem_univ i) (h0 f)
  rw [H, zero_div]

private theorem factor_convolve (p : Polynomial ℚ) (M m : ℕ) :
    PowerSeries.coeff m ((p : PowerSeries ℚ)*reciprocal M) =
      ∑ j : Fin (m+1), p.coeff j.val * ((M + (m-j.val)).choose M : ℚ) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Fin.sum_univ_eq_sum_range (fun j => p.coeff j * ((M + (m-j)).choose M : ℚ))]
  simp [reciprocal, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]


def numerator (r : ℕ) : MvPolynomial (Fin r) ℚ :=
  ∑ a : (i : Fin r) → Fin (coverBound i+1),
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (a i).val))
      (numeratorCoeff (fun i => (a i).val))

theorem coeff_numerator {r : ℕ} (d : Fin r →₀ ℕ) :
    MvPolynomial.coeff d (numerator r) = numeratorCoeff (fun i => d i) := by
  classical
  rw [numerator, MvPolynomial.coeff_sum]
  by_cases hd : ∀ i, d i ≤ coverBound i
  · let a : (i : Fin r) → Fin (coverBound i+1) := fun i => ⟨d i, Nat.lt_succ_iff.mpr (hd i)⟩
    rw [sum_eq_single a]
    · have he : Finsupp.equivFunOnFinite.symm (fun i => (a i).val) = d := by ext; rfl
      simp [he, a]
    · intro b _ hba
      have hn : Finsupp.equivFunOnFinite.symm (fun i => (b i).val) ≠ d := by
        intro hb
        apply hba
        funext i
        exact Fin.ext (DFunLike.congr_fun hb i)
      simp [MvPolynomial.coeff_monomial, hn]
    · simp
  · obtain ⟨i, hi⟩ := not_forall.mp hd
    rw [numeratorCoeff_outside _ i (by omega)]
    apply sum_eq_zero
    intro b _
    have hn : Finsupp.equivFunOnFinite.symm (fun j => (b j).val) ≠ d := by
      intro h
      have hh : (b i).val = d i := DFunLike.congr_fun h i
      have := (b i).isLt
      omega
    simp [MvPolynomial.coeff_monomial, hn]


theorem weyl_convolution {r : ℕ} (m : Fin r → ℕ) :
    weyl m = ∑ a : (i : Fin r) → Fin (m i+1), numeratorCoeff (fun i => (a i).val) *
      ∏ i, ((coverBound i + (m i-(a i).val)).choose (coverBound i) : ℚ) := by
  classical
  rw [common_denominator]
  simp_rw [factor_convolve, Fintype.prod_sum, Finset.prod_mul_distrib]
  rw [sum_comm, Finset.sum_div]
  apply sum_congr rfl
  intro a _
  simp only [numeratorCoeff, ← Finset.sum_mul]
  ring

end FlagWeyl
end

namespace FlagMinimal
open Finset FlagWeyl
noncomputable section

def numeratorAt {r : ℕ} (z : Fin r → ℚ) :=
  (∑ f : Marking r, ∏ i : Fin r, (factor (coverBound i) (multiplicity f i)).eval (z i)) /
    (lengthProduct r : ℚ)

private def constantHistory (b : Bool) : (k : ℕ) → History k
  | 0 => ()
  | k+1 => (constantHistory b k,b)

private theorem full_used (k : ℕ) : used (constantHistory true k) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [constantHistory,used,ih]

private theorem no_used (k : ℕ) : used (constantHistory false k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [constantHistory,used,ih]

private theorem ways_positive {k : ℕ} (h : History k) : 0 < ways h := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos (ih h.1) (Nat.succ_pos _)

private theorem factor_nonneg (M k : ℕ) (z : ℚ) (hl : 0≤z) (hu : z≤1) :
    0 ≤ (factor M k).eval z := by
  simp only [factor,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_X]
  apply sum_nonneg
  intro h _
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hl _)) (pow_nonneg (by linarith) _)

private theorem factor_positive_at_zero (M k : ℕ) : 0 < (factor M k).eval 0 := by
  simp only [factor,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_X,sub_zero,one_pow,mul_one]
  apply lt_of_lt_of_le _ (single_le_sum (f := fun h : History k => (ways h : ℚ)*0^used h)
    (fun _ _ => by positivity) (mem_univ (constantHistory false k)))
  rw [no_used,pow_zero,mul_one]
  exact_mod_cast ways_positive (constantHistory false k)

private theorem factor_positive_at_one (k : ℕ) : 0 < (factor k k).eval 1 := by
  simp only [factor,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_X,sub_self,one_pow,mul_one]
  apply lt_of_lt_of_le _ (single_le_sum (f := fun h : History k => (ways h : ℚ)*0^(k-used h))
    (fun _ _ => by positivity) (mem_univ (constantHistory true k)))
  rw [full_used,Nat.sub_self,pow_zero,mul_one]
  exact_mod_cast ways_positive (constantHistory true k)

private def focussed {r : ℕ} (i : Fin r) : Marking r := fun I =>
  if h : i ∈ cells I then ⟨i,h⟩ else ⟨I.val.1,mem_Icc.mpr ⟨le_rfl,I.property⟩⟩

private theorem focussed_count {r : ℕ} (i : Fin r) :
    multiplicity (focussed i) i = coverBound i := by
  rw [← covering_count]
  unfold FlagWeyl.multiplicity
  apply congrArg Finset.card
  ext I
  simp only [mem_filter,mem_univ,true_and]
  by_cases h : i∈cells I
  · simp [focussed,h]
  · exact ⟨fun he => False.elim (h (he ▸ (focussed i I).property)),fun hh => False.elim (h hh)⟩

theorem noncancellation {r : ℕ} (i : Fin r) :
    0 < numeratorAt (fun j => if j=i then 1 else 0) := by
  unfold numeratorAt
  apply div_pos
  · let V (f : Marking r) (j : Fin r) :=
      (factor (coverBound j) (multiplicity f j)).eval (if j=i then (1:ℚ) else 0)
    apply lt_of_lt_of_le _ (single_le_sum (f := fun f : Marking r => ∏ j,V f j)
      (fun f _ => prod_nonneg (fun j _ => factor_nonneg _ _ _ (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)))
      (mem_univ (focussed i)))
    apply prod_pos
    intro j _
    by_cases h : j=i
    · subst j
      simpa [V,focussed_count] using factor_positive_at_one (coverBound i)
    · simpa [V,h] using factor_positive_at_zero (coverBound j) (multiplicity (focussed i) j)
  · change 0 < ((∏ I : Interval r,(cells I).card : ℕ):ℚ)
    apply Nat.cast_pos.mpr
    apply prod_pos
    intro I _
    exact Finset.card_pos.mpr ⟨I.val.1,mem_Icc.mpr ⟨le_rfl,I.property⟩⟩

end
end FlagMinimal

namespace FlagBranch

open Finset Matrix


noncomputable def interlaces {r : ℕ} (x : Fin (r + 1) → ℤ) : Finset (Fin r → ℤ) :=
  Fintype.piFinset (fun i => Ico (x i.castSucc) (x i.succ))

@[simp] theorem mem_interlaces {r : ℕ} {x : Fin (r+1) → ℤ} {y : Fin r → ℤ} :
    y ∈ interlaces x ↔ ∀ i, x i.castSucc ≤ y i ∧ y i < x i.succ := by
  simp [interlaces, Fintype.mem_piFinset]

theorem choose_interval (a b : ℤ) (h : a ≤ b) (j : ℕ) :
    ∑ z ∈ Ico a b, Ring.choose z j = Ring.choose b (j+1) - Ring.choose a (j+1) := by
  have aux (n : ℕ) : ∑ z ∈ Ico a (a+n), Ring.choose z j =
      Ring.choose (a+n) (j+1) - Ring.choose a (j+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hu : Ico a (a + (n+1:ℕ)) = insert (a+n) (Ico a (a+n)) := by
        ext k
        simp only [mem_Ico, mem_insert, Nat.cast_add, Nat.cast_one]
        omega
      rw [hu, sum_insert (by simp), ih, Nat.cast_succ, ← add_assoc, Ring.choose_succ_succ]
      ring
  have hb : a + ((b-a).toNat : ℤ) = b := by omega
  simpa only [hb] using aux (b-a).toNat

def binomMatrix {r : ℕ} (x : Fin r → ℤ) : Matrix (Fin r) (Fin r) ℤ :=
  of fun i j => Ring.choose (x i) j.val

private def shift {R : Type*} [CommRing R] (r : ℕ) : Matrix (Fin (r+1)) (Fin (r+1)) R :=
  Fin.cases 0 fun i => (1 : Matrix (Fin (r+1)) (Fin (r+1)) R) i.castSucc

private def difference {R : Type*} [CommRing R] (r : ℕ) : Matrix (Fin (r+1)) (Fin (r+1)) R :=
  1 - shift r

private theorem difference_det {R : Type*} [CommRing R] (r : ℕ) :
    (difference (R := R) r).det = 1 := by
  have hzero {i j : Fin (r+1)} (hij : i < j) : difference (R := R) r i j = 0 := by
    refine Fin.cases ?_ (fun k hk => ?_) i hij
    · intro hj
      simp [difference, shift, ne_of_lt hj]
    · have hkj : k.castSucc ≠ j := by
        have : k.castSucc < k.succ := Fin.castSucc_lt_succ
        exact ne_of_lt (lt_trans this hk)
      simp [difference, shift, ne_of_lt hk, hkj]
  rw [det_of_isLowerTriangular _ (fun _ _ h => hzero h)]
  apply prod_eq_one
  intro i _
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [difference, shift]
  · simp [difference, shift, ne_of_lt (Fin.castSucc_lt_succ : k.castSucc < k.succ)]

private theorem difference_mul {R : Type*} [CommRing R] {r : ℕ}
    (A : Matrix (Fin (r+1)) (Fin (r+1)) R) :
    difference r * A = Fin.cases (A 0) (fun i => A i.succ - A i.castSucc) := by
  ext i j
  rw [difference, sub_mul, one_mul]
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [Matrix.mul_apply, shift]
  · simp [Matrix.mul_apply, shift, Matrix.one_apply]

theorem det_first_difference {R : Type*} [CommRing R] {r : ℕ}
    (A : Matrix (Fin (r+1)) (Fin (r+1)) R) (hA : ∀ i, A i 0 = 1) :
    A.det = (of (fun i j : Fin r => A i.succ j.succ - A i.castSucc j.succ)).det := by
  let B := difference r * A
  have h : B.det = A.det := by simp [B, Matrix.det_mul, difference_det]
  rw [← h, det_succ_column_zero, Fin.sum_univ_succ]
  have h0 (i : Fin r) : B i.succ 0 = 0 := by simp [B, difference_mul, hA]
  have h1 : B 0 0 = 1 := by simp [B, difference_mul, hA]
  simp only [Fin.val_zero, pow_zero, h1, mul_one, Fin.succAbove_zero, one_mul, h0, mul_zero,
    zero_mul, sum_const_zero, add_zero]
  congr 1
  ext i j
  change B i.succ j.succ = A i.succ j.succ - A i.castSucc j.succ
  simp [B, difference_mul]


theorem branching_det {r : ℕ} (x : Fin (r+1) → ℤ)
    (hx : ∀ i : Fin r, x i.castSucc ≤ x i.succ) :
    ∑ y ∈ interlaces x, (binomMatrix y).det = (binomMatrix x).det := by
  let g : Fin r → ℤ → Fin r → ℤ := fun _ z j => Ring.choose z j.val
  have hd := (Matrix.detRowAlternating (R := ℤ) (n := Fin r)).toMultilinearMap.map_sum_finset
    g (fun i => Ico (x i.castSucc) (x i.succ))
  calc
    _ = Matrix.det (of fun i j => (∑ z ∈ Ico (x i.castSucc) (x i.succ), g i z) j) := hd.symm
    _ = _ := by
      rw [det_first_difference (binomMatrix x) (by simp [binomMatrix])]
      congr 1
      ext i j
      simp [g, binomMatrix, choose_interval _ _ (hx i), Finset.sum_apply]


def normalized {r : ℕ} (x : Fin r → ℤ) : ℚ :=
  ((Matrix.vandermonde x).det : ℚ) / ∏ j : Fin r, (j.val.factorial : ℚ)

theorem normalized_product {r : ℕ} (x : Fin r → ℤ) :
    normalized x = (∏ i : Fin r, ∏ j ∈ Ioi i, ((x j : ℚ) - (x i : ℚ))) /
      ∏ j : Fin r, (j.val.factorial : ℚ) := by
  simp [normalized, Matrix.det_vandermonde]

theorem normalized_eq_det {r : ℕ} (x : Fin r → ℤ) :
    normalized x = ((binomMatrix x).det : ℚ) := by
  have h := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x
    (fun i => descPochhammer ℤ i) (fun i => descPochhammer_natDegree ℤ i)
    (fun i => monic_descPochhammer ℤ i)
  have eqM : (of fun i j : Fin r => (descPochhammer ℤ j.val).eval (x i)) =
      of (fun i j : Fin r => (j.val.factorial : ℤ) * binomMatrix x i j) := by
    ext i j
    simp [binomMatrix, Polynomial.eval_eq_smeval, Ring.descPochhammer_eq_factorial_smul_choose]
  rw [eqM, det_mul_row] at h
  unfold normalized
  rw [h, Int.cast_mul, Int.cast_prod]
  simp only [Int.cast_natCast]
  have hn : (∏ j : Fin r, (j.val.factorial : ℚ)) ≠ 0 := by positivity
  field_simp

theorem branching {r : ℕ} (x : Fin (r+1) → ℤ)
    (hx : ∀ i : Fin r, x i.castSucc ≤ x i.succ) :
    ∑ y ∈ interlaces x, normalized y = normalized x := by
  simp_rw [normalized_eq_det]
  exact_mod_cast branching_det x hx

theorem normalized_pairProduct {r : ℕ} (x : Fin r → ℤ) :
    normalized x = ∏ i : Fin r, ∏ j ∈ Ioi i, ((x j : ℚ) - (x i : ℚ)) / (j.val-i.val : ℚ) := by
  rw [normalized_product]
  simp_rw [Finset.prod_div_distrib]
  congr 1
  rw [← Matrix.det_vandermonde (fun i : Fin r => (i.val : ℚ))]
  cases r with
  | zero => simp
  | succ r =>
    rw [Matrix.det_vandermonde_id_eq_superFactorial]
    norm_cast
    simp [Fin.prod_univ_eq_prod_range]

theorem strictMono_of_mem {r : ℕ} {x : Fin (r+1) → ℤ} {y : Fin r → ℤ}
    (hy : y ∈ interlaces x) : StrictMono y := by
  cases r with
  | zero => intro i; exact i.elim0
  | succ r =>
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    exact lt_of_lt_of_le ((mem_interlaces.mp hy i.castSucc).2) ((mem_interlaces.mp hy i.succ).1)


def Pattern : (r : ℕ) → (Fin r → ℤ) → Type
  | 0, _ => PUnit
  | r+1, x => (y : ↥(interlaces x)) × Pattern r y.val

instance finitePattern {r : ℕ} (x : Fin r → ℤ) : Finite (Pattern r x) := by
  induction r with
  | zero => change Finite PUnit.{1}; infer_instance
  | succ r ih =>
    change Finite ((y : ↥(interlaces x)) × Pattern r y.val)
    have (y : ↥(interlaces x)) : Finite (Pattern r y.val) := ih y.val
    infer_instance

theorem card_pattern {r : ℕ} (x : Fin r → ℤ) (hx : Monotone x) :
    (Nat.card (Pattern r x) : ℚ) = normalized x := by
  classical
  induction r with
  | zero => simp [Pattern, normalized]
  | succ r ih =>
    change (Nat.card ((y : ↥(interlaces x)) × Pattern r y.val) : ℚ) = _
    rw [Nat.card_sigma, Nat.cast_sum, ← branching x (fun i => hx Fin.castSucc_lt_succ.le),
      ← sum_coe_sort (interlaces x) normalized]
    apply sum_congr rfl
    intro y _
    exact ih y.val (strictMono_of_mem y.property).monotone

end FlagBranch

namespace FlagColumns










def FixedLT {n i : ℕ} (a b : Fixed n i) : Prop :=
  (∀ j, a j ≤ b j) ∧ a ≠ b

def IsChain {n i L : ℕ} (c : Fin L → Fixed n i) : Prop :=
  ∀ ⦃j k : Fin L⦄, j < k → FixedLT (c j) (c k)

private theorem index_le_value {i : ℕ} (f : Fin i → ℕ) (hf : StrictMono f)
    (j : Fin i) : j.val ≤ f j := by
  rcases j with ⟨j,hj⟩
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have hprev := ih (by omega)
    have hlt := hf (show (⟨j,by omega⟩ : Fin i) < ⟨j+1,hj⟩ by simp)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt hprev hlt)

private theorem entry_bounds {n i : ℕ} (c : Fixed n i) (j : Fin i) :
    j.val ≤ (c j).val ∧ (c j).val ≤ j.val+(n-i) := by
  have h₁ := index_le_value (fun k => (c k).val)
    (fun _ _ h => c.strictMono h) j
  have h₂ := index_le_value (fun k => (c k.rev).rev.val)
    (fun _ _ h => Fin.rev_strictAnti (c.strictMono (Fin.rev_strictAnti h))) j.rev
  simp only [Fin.rev_rev,Fin.val_rev] at h₂
  have hj := j.isLt
  have hc := (c j).isLt
  omega

def rank {n i : ℕ} (c : Fixed n i) : ℕ := ∑ j, ((c j).val - j.val)

theorem rank_le {n i : ℕ} (c : Fixed n i) : rank c ≤ i*(n-i) := by
  calc
    _ ≤ ∑ _j : Fin i, (n-i) := Finset.sum_le_sum fun j _ => by
      have := (entry_bounds c j).2
      omega
    _ = _ := by simp

theorem rank_strict {n i : ℕ} {a b : Fixed n i} (h : FixedLT a b) : rank a < rank b := by
  obtain ⟨hle,hne⟩ := h
  have hex : ∃ j, a j ≠ b j := by
    by_contra! he
    exact hne (RelEmbedding.ext he)
  obtain ⟨j,hj⟩ := hex
  apply Finset.sum_lt_sum (fun k _ => Nat.sub_le_sub_right (hle k) _)
  refine ⟨j,Finset.mem_univ _,?_⟩
  have hlt : (a j).val < (b j).val := (lt_of_le_of_ne (hle j) hj : a j < b j)
  have := (entry_bounds a j).1
  omega

theorem fixed_length_bound {n i L : ℕ} {c : Fin L → Fixed n i} (hc : IsChain c) :
    L ≤ i*(n-i)+1 := by
  let f (j : Fin L) : Fin (i*(n-i)+1) := ⟨rank (c j),Nat.lt_succ_of_le (rank_le _)⟩
  have hf : StrictMono f := fun _ _ h => rank_strict (hc h)
  simpa using Fintype.card_le_of_injective f hf.injective


private def filled {i : ℕ} (d t : ℕ) (j : Fin i) : Finset (Fin d) :=
  Finset.univ.filter (fun h => (finProdFinEquiv (j.rev,h)).val < t)

private theorem filled_row {i : ℕ} (d t : ℕ) {j k : Fin i} (hjk : j ≤ k) :
    filled d t j ⊆ filled d t k := by
  intro h hh
  simp only [filled,Finset.mem_filter,Finset.mem_univ,true_and] at *
  exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left d (Fin.rev_anti hjk)) _) hh

private theorem filled_time {i : ℕ} (d : ℕ) {s t : ℕ} (hst : s ≤ t) (j : Fin i) :
    filled d s j ⊆ filled d t j := by
  intro h hh
  simp only [filled,Finset.mem_filter,Finset.mem_univ,true_and] at *
  exact lt_of_lt_of_le hh hst

def saturated {n i : ℕ} (hi : i ≤ n) (t : Fin (i*(n-i)+1)) : Fixed n i :=
  OrderEmbedding.ofStrictMono
    (fun j : Fin i => (⟨j.val+(filled (n-i) t.val j).card,by
      have hcard := Finset.card_le_univ (filled (n-i) t.val j)
      simp only [Fintype.card_fin] at hcard
      have := j.isLt
      omega⟩ : Fin n))
    (by
      intro j k hjk
      exact Nat.add_lt_add_of_lt_of_le hjk (Finset.card_le_card (filled_row _ _ hjk.le)))

theorem saturated_isChain {n i : ℕ} (hi : i ≤ n) : IsChain (saturated hi) := by
  intro s t hst
  have htime (j : Fin i) := filled_time (n-i) hst.le j
  refine ⟨fun j => Nat.add_le_add_left (Finset.card_le_card (htime j)) _, ?_⟩
  have hs : s.val < i*(n-i) := by have := t.isLt; exact by omega
  obtain ⟨⟨r,h⟩,he⟩ := finProdFinEquiv.surjective (⟨s.val,hs⟩ : Fin (i*(n-i)))
  have he' : (finProdFinEquiv (r,h)).val = s.val := congrArg Fin.val he
  have h₁ : h ∉ filled (n-i) s.val r.rev := by
    simp only [filled,Finset.mem_filter,Finset.mem_univ,true_and,Fin.rev_rev,he',lt_self_iff_false,not_false_eq_true]
  have h₂ : h ∈ filled (n-i) t.val r.rev := by
    simpa only [filled,Finset.mem_filter,Finset.mem_univ,true_and,Fin.rev_rev,he'] using (show s.val < t.val from hst)
  have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨htime r.rev,fun eq => h₁ (eq ▸ h₂)⟩)
  intro eq
  have hh := congrArg (fun (e : Fixed n i) => (e r.rev).val) eq
  change r.rev.val + (filled (n-i) s.val r.rev).card =
    r.rev.val + (filled (n-i) t.val r.rev).card at hh
  omega

theorem fixed_length_attained {n i : ℕ} (hi : i ≤ n) :
    ∃ c : Fin (i*(n-i)+1) → Fixed n i, IsChain c :=
  ⟨saturated hi,saturated_isChain hi⟩


def StrictColumns {n L : ℕ} (C : Fin L → Column n) : Prop :=
  ∀ ⦃j k : Fin L⦄, j < k → Before (C j) (C k) ∧ C j ≠ C k

private theorem same_height {n i : ℕ} {a b : Column n} (h : Before a b)
    (hne : a ≠ b) (ha : a.val.card=i) (hb : b.val.card=i) :
    FixedLT (a.val.orderEmbOfFin ha) (b.val.orderEmbOfFin hb) := by
  obtain ⟨hab,h⟩ := h
  constructor
  · intro j
    let k : Fin b.val.card := Fin.cast hb.symm j
    have hk := h k
    simpa [entries,Finset.orderEmbOfFin_apply,k] using hk
  · intro he
    apply hne
    apply Subtype.ext
    rw [← Finset.image_orderEmbOfFin_univ a.val ha,
      ← Finset.image_orderEmbOfFin_univ b.val hb,he]

theorem height_frequency {n L : ℕ} {C : Fin L → Column n} (hC : StrictColumns C) (i : ℕ) :
    (Finset.univ.filter (fun j => (C j).val.card = i)).card ≤ i*(n-i)+1 := by
  let J := Finset.univ.filter (fun j => (C j).val.card = i)
  let lookup := J.orderEmbOfFin rfl
  have hj (t : Fin J.card) : (C (lookup t)).val.card=i :=
    (Finset.mem_filter.mp (J.orderEmbOfFin_mem rfl t)).2
  let c (t : Fin J.card) := (C (lookup t)).val.orderEmbOfFin (hj t)
  apply fixed_length_bound (c:=c)
  intro j k hjk
  obtain ⟨hab,hne⟩ := hC (lookup.strictMono hjk)
  exact same_height hab hne (hj j) (hj k)






theorem support_frequency {n : ℕ} {C : Finset (Column n)} (hc : C ∈ supports n) (i : ℕ) :
    (C.filter (fun a => a.val.card=i)).card ≤ i*(n-i)+1 := by
  classical
  let H := C.filter (fun a => a.val.card=i)
  have freq (a : ↥H) : a.val.val.card=i := (Finset.mem_filter.mp a.property).2
  let f (a : ↥H) := a.val.val.orderEmbOfFin (freq a)
  let R (a : ↥H) : Fin (i*(n-i)+1) := ⟨rank (f a),Nat.lt_succ_of_le (rank_le _)⟩
  have hR : Function.Injective R := by
    intro a b hab
    by_contra hne
    have hne' : a.val ≠ b.val := fun e => hne (Subtype.ext e)
    have he : rank (f a) = rank (f b) := congrArg Fin.val hab
    have hcomp := (Finset.mem_filter.mp hc).2 a.val (Finset.mem_filter.mp a.property).1
      b.val (Finset.mem_filter.mp b.property).1
    rcases hcomp with h | h
    · exact (rank_strict (same_height h hne' (freq a) (freq b))).ne he
    · exact (rank_strict (same_height h (Ne.symm hne') (freq b) (freq a))).ne he.symm
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective R hR

theorem color_frequency {n : ℕ} {C : Finset (Column n)} (hc : C ∈ supports n)
    (i : Fin (n-1)) :
    (C.filter (fun a => color a = i)).card ≤ (i.val+1)*(n-(i.val+1))+1 := by
  have he (a : Column n) : color a = i ↔ a.val.card=i.val+1 := by
    rw [Fin.ext_iff]
    change a.val.card-1=i.val ↔ _
    have h := a.property
    omega
  simpa only [he] using support_frequency hc (i.val+1)

end FlagColumns

namespace FlagChains

open Finset
variable {α ι : Type*}


def chains [Fintype α] [PartialOrder α] [DecidableLE α] : Finset (Finset α) :=
  univ.powerset.filter fun C => ∀ a ∈ C, ∀ b ∈ C, a ≤ b ∨ b ≤ a

variable [DecidableEq ι] [Fintype ι]








def ways (k m : ℕ) : ℕ := if k ≤ m then k.multichoose (m-k) else 0

private theorem repeat_sum {β : Type*} [Fintype β] {m : ℕ} (f : Repeats β m) :
    (∑ j, f.val j) + Fintype.card β = m := by simpa [sum_add_distrib] using f.property

noncomputable def repeatEquiv (β : Type*) [Fintype β] (m : ℕ) (hm : Fintype.card β ≤ m) :
    Repeats β m ≃ Sym β (m - Fintype.card β) := by
  classical
  refine Equiv.trans ?_ (Sym.equivNatSumOfFintype β _).symm
  exact Equiv.subtypeEquivRight fun f => by simp [sum_add_distrib]; omega

instance (β : Type*) [Fintype β] (m : ℕ) : Finite (Repeats β m) := by
  classical
  by_cases hm : Fintype.card β ≤ m
  · exact Finite.of_equiv _ (repeatEquiv β m hm).symm
  · have : IsEmpty (Repeats β m) := ⟨fun f => hm (by have := repeat_sum f; omega)⟩
    infer_instance

theorem card_repeats (β : Type*) [Fintype β] (m : ℕ) :
    Nat.card (Repeats β m) = ways (Fintype.card β) m := by
  classical
  by_cases hm : Fintype.card β ≤ m
  · rw [Nat.card_congr (repeatEquiv β m hm), Sym.natCard_sym_eq_multichoose, ways, if_pos hm,
      Nat.card_eq_fintype_card]
  · have : IsEmpty (Repeats β m) := ⟨fun f => hm (by have := repeat_sum f; omega)⟩
    simp [ways, hm]




theorem card_multichain (S : Finset (Finset α)) (color : α → ι) (m : ι → ℕ) :
    Nat.card (Multichain S color m) = ∑ C ∈ S, ∏ i, ways (profile color C i) (m i) := by
  classical
  rw [Nat.card_sigma]
  simp_rw [Nat.card_pi, card_repeats, Fintype.card_coe]
  exact Finset.sum_coe_sort S (fun C => ∏ i, ways (profile color C i) (m i))

omit [Fintype ι] in
private theorem coeff_single_variable {R : Type*} [CommSemiring R] (i : ι) (f : PowerSeries R)
    (d : ι →₀ ℕ) :
    (f.toMvPowerSeries i).coeff d = if d = Finsupp.single i (d i) then f.coeff (d i) else 0 := by
  classical
  by_cases h : d = Finsupp.single i (d i)
  · rw [if_pos h, PowerSeries.toMvPowerSeries_apply]
    have hk := MvPowerSeries.coeff_embDomain_rename (Function.Embedding.punit i)
      f (Finsupp.single () (d i))
    rw [Finsupp.embDomain_single] at hk
    change MvPowerSeries.coeff (Finsupp.single i (d i))
      ((MvPowerSeries.rename (fun _ : Unit => i)) f) = f.coeff (d i) at hk
    rwa [← h] at hk
  · rw [if_neg h, PowerSeries.toMvPowerSeries_apply]
    apply MvPowerSeries.coeff_rename_eq_zero
    rintro ⟨w, hw⟩
    rw [Finsupp.unique_single w, Finsupp.mapDomain_single] at hw
    subst d
    simp at h


theorem coeff_separate {R : Type*} [CommSemiring R] (f : ι → PowerSeries R) (d : ι →₀ ℕ) :
    MvPowerSeries.coeff d (∏ i, (f i).toMvPowerSeries i) = ∏ i, (f i).coeff (d i) := by
  classical
  let diag : ι →₀ (ι →₀ ℕ) := Finsupp.equivFunOnFinite.symm (fun i => Finsupp.single i (d i))
  have diag_apply (i : ι) : diag i = Finsupp.single i (d i) := rfl
  rw [MvPowerSeries.coeff_prod, sum_eq_single diag]
  · simp [diag_apply, coeff_single_variable]
  · intro l hl hne
    obtain ⟨htotal, _⟩ := mem_finsuppAntidiag.mp hl
    have hoff : ∃ i, l i ≠ Finsupp.single i (l i i) := by
      by_contra! hpure
      apply hne
      ext i j
      have hcoord : d i = l i i := calc
        d i = ∑ a, l a i := by rw [← htotal, Finsupp.finsetSum_apply]
        _ = ∑ a, Finsupp.single a (l a a) i :=
          sum_congr rfl fun a _ => DFunLike.congr_fun (hpure a) i
        _ = l i i := by simp [Finsupp.single_apply]
      rw [diag_apply, hcoord]
      exact DFunLike.congr_fun (hpure i) j
    obtain ⟨i, hi⟩ := hoff
    apply prod_eq_zero (mem_univ i)
    simp [coeff_single_variable, hi]
  · intro h
    exact (h (mem_finsuppAntidiag.mpr ⟨by simp [diag_apply], subset_univ _⟩)).elim

noncomputable def blockSeries (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.X ^ k * (PowerSeries.invOneSubPow ℤ k).val

theorem coeff_block (k m : ℕ) : (blockSeries k).coeff m = (ways k m : ℤ) := by
  rw [blockSeries, PowerSeries.coeff_X_pow_mul', ways]
  split_ifs with h
  · cases k with
    | zero =>
      cases m <;> simp [PowerSeries.invOneSubPow_zero, PowerSeries.coeff_one]
    | succ k =>
      rw [PowerSeries.invOneSubPow, PowerSeries.coeff_mk, Nat.multichoose_eq]
      congr 1
      have H := Nat.choose_symm (by omega : m - (k + 1) ≤ k + (m - (k+1)))
      simpa only [show k + 1 + (m - (k+1)) - 1 = k + (m - (k+1)) by omega,
        Nat.add_sub_cancel] using H
  · simp

theorem clear_block (k D : ℕ) (h : k ≤ D) :
    (1-PowerSeries.X)^D * blockSeries k =
      PowerSeries.X^k * (1-PowerSeries.X : PowerSeries ℤ)^(D-k) := by
  unfold blockSeries
  rw [mul_left_comm, ← PowerSeries.one_sub_pow_add_mul_invOneSubPow_val_eq_one_sub_pow ℤ (D-k) k,
    Nat.sub_add_cancel h]

noncomputable def series (S : Finset (Finset α)) (color : α → ι) : MvPowerSeries ι ℤ :=
  ∑ C ∈ S, ∏ i, (blockSeries (profile color C i)).toMvPowerSeries i

theorem coeff_series (S : Finset (Finset α)) (color : α → ι) (d : ι →₀ ℕ) :
    (series S color).coeff d = (Nat.card (Multichain S color d) : ℤ) := by
  classical
  simp [series, map_sum, coeff_separate, coeff_block, card_multichain]

def numerator {R : Type*} [CommRing R] (S : Finset (Finset α)) (color : α → ι)
    (D : ι → ℕ) (z : ι → R) : R :=
  ∑ C ∈ S, ∏ i, z i ^ profile color C i * (1-z i)^(D i-profile color C i)

theorem clear_series (S : Finset (Finset α)) (color : α → ι) (D : ι → ℕ)
    (h : ∀ C ∈ S, ∀ i, profile color C i ≤ D i) :
    (∏ i, (1-MvPowerSeries.X i)^D i) * series S color =
      numerator S color D (MvPowerSeries.X (R := ℤ)) := by
  classical
  unfold series numerator
  rw [mul_sum]
  apply sum_congr rfl
  intro C hC
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simpa using congrArg (PowerSeries.toMvPowerSeries (R := ℤ) i)
    (clear_block (profile color C i) (D i) (h C hC i))

private theorem subset_power {R : Type*} [CommRing R] (z : R) (k d : ℕ) :
    z^k * (1-z)^d =
      ∑ A : Finset (Fin d), (-1:R)^A.card * z^(k + A.card) := by
  classical
  have H := Fintype.sum_pow_mul_eq_add_pow (Fin d) (-z) (1:R)
  simp only [one_pow, mul_one, Fintype.card_fin] at H
  rw [show 1-z = -z+1 by ring, ← H, mul_sum]
  apply sum_congr rfl
  intro A _
  rw [neg_eq_neg_one_mul, mul_pow, pow_add]
  ring

theorem numerator_decorated {R : Type*} [CommRing R] (S : Finset (Finset α)) (color : α → ι)
    (D : ι → ℕ) (z : ι → R) :
    numerator S color D z = ∑ C ∈ S,
      ∑ A : (i : ι) → Finset (Fin (D i - profile color C i)),
        ∏ i, (-1:R)^(A i).card * z i^(profile color C i + (A i).card) := by
  classical
  unfold numerator
  apply sum_congr rfl
  intro C _
  simp_rw [subset_power]
  exact Fintype.prod_sum _

private theorem coeff_signed_monomial (a e : ι → ℕ) (d : ι →₀ ℕ) :
    MvPowerSeries.coeff d (∏ i, (-1 : MvPowerSeries ι ℤ)^(a i) * (MvPowerSeries.X i)^(e i)) =
      if (∀ i, d i = e i) then (-1 : ℤ)^(∑ i, a i) else 0 := by
  classical
  rw [prod_mul_distrib, prod_pow_eq_pow_sum]
  simp_rw [MvPowerSeries.X_pow_eq]
  rw [MvPowerSeries.prod_monomial]
  simp only [prod_const_one]
  have hc : (-1 : MvPowerSeries ι ℤ)^(∑ i, a i) = MvPowerSeries.C ((-1:ℤ)^(∑ i, a i)) := by simp
  rw [hc, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial]
  have he : d = ∑ i, Finsupp.single i (e i) ↔ ∀ i, d i = e i := by
    simp only [DFunLike.ext_iff, Finsupp.finsetSum_apply, Finsupp.single_apply, sum_ite_eq']
    simp
  by_cases h : ∀ i, d i = e i
  · rw [if_pos h, if_pos (he.mpr h), mul_one]
  · rw [if_neg h, if_neg (mt he.mp h), mul_zero]

theorem coeff_numerator (S : Finset (Finset α)) (color : α → ι)
    (D : ι → ℕ) (d : ι →₀ ℕ) :
    MvPowerSeries.coeff d (numerator S color D (MvPowerSeries.X (R := ℤ))) =
      ∑ C ∈ S, ∑ A : (i : ι) → Finset (Fin (D i - profile color C i)),
        if (∀ i, d i = profile color C i + (A i).card) then
          (-1:ℤ)^(∑ i, (A i).card) else 0 := by
  classical
  rw [numerator_decorated]
  simp only [map_sum, coeff_signed_monomial]

end FlagChains

namespace FlagHistogram
open Finset FlagChains
noncomputable section
variable {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]

def Histogram (S : Finset (Finset α)) (color : α → ι) (m : ι → ℕ) :=
  {w : α → ℕ // (univ.filter fun a => 0 < w a) ∈ S ∧
    ∀ i, (∑ a ∈ univ.filter (fun a => color a=i), w a) = m i}

private def expand {S : Finset (Finset α)} {color : α → ι} {m : ι → ℕ}
    (u : Multichain S color m) (a : α) : ℕ :=
  if h : a ∈ u.1.val then
    (u.2 (color a)).val ⟨a,mem_filter.mpr ⟨h,rfl⟩⟩ + 1 else 0

private theorem support {S : Finset (Finset α)} {color : α → ι} {m : ι → ℕ}
    (u : Multichain S color m) : univ.filter (fun a => 0<expand u a) = u.1.val := by
  ext a
  by_cases h : a∈u.1.val <;> simp [expand,h]

private theorem fiber_sum (C : Finset α) (color : α → ι) (w : α → ℕ)
    (hz : ∀ a, a ∉ C → w a=0) (i : ι) :
    (∑ a ∈ univ.filter (fun a => color a=i), w a) =
      ∑ a : ↥(fiber color C i), w a.val := by
  rw [sum_coe_sort]
  symm
  apply sum_subset_zero_on_sdiff
  · intro a ha
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩
  · intro a ha
    obtain ⟨hc,hn⟩ := mem_sdiff.mp ha
    apply hz
    exact fun h => hn (mem_filter.mpr ⟨h,(mem_filter.mp hc).2⟩)
  · intro _ _; rfl

private def toHistogram (S : Finset (Finset α)) (color : α → ι) (m : ι → ℕ)
    (u : Multichain S color m) : Histogram S color m := by
  refine ⟨expand u,support u ▸ u.1.property,?_⟩
  intro i
  rw [fiber_sum u.1.val color _ (fun a ha => by simp [expand,ha])]
  rw [←(u.2 i).property]
  apply sum_congr rfl
  rintro ⟨a,ha⟩ _
  obtain ⟨hc,e⟩ := mem_filter.mp ha
  subst i
  simp [expand,hc]

private theorem to_inj (S : Finset (Finset α)) (color : α → ι) (m : ι → ℕ) :
    Function.Injective (toHistogram S color m) := by
  rintro ⟨⟨C,hC⟩,f⟩ ⟨⟨D,hD⟩,g⟩ h
  have hh := congrArg Subtype.val h
  change expand ⟨⟨C,hC⟩,f⟩ = expand ⟨⟨D,hD⟩,g⟩ at hh
  have he : C=D := by
    exact (support (⟨⟨C,hC⟩,f⟩ : Multichain S color m)).symm.trans
      ((congrArg (fun w : α → ℕ => univ.filter (fun a => 0<w a)) hh).trans
        (support (⟨⟨D,hD⟩,g⟩ : Multichain S color m)))
  subst D
  suffices eq : f=g by subst g; rfl
  funext i
  apply Subtype.ext
  funext a
  obtain ⟨a,ha⟩ := a
  obtain ⟨hc,e⟩ := mem_filter.mp ha
  subst i
  have vv := congrFun hh a
  simpa [expand,hc] using vv

private theorem to_surj (S : Finset (Finset α)) (color : α → ι) (m : ι → ℕ) :
    Function.Surjective (toHistogram S color m) := by
  rintro ⟨w,hs,hm⟩
  let C := univ.filter (fun a => 0<w a)
  have hz (a : α) (h : a ∉ C) : w a=0 := by simpa [C] using h
  have hp (i : ι) (a : ↥(fiber color C i)) : 0 < w a.val := by
    exact (mem_filter.mp (mem_filter.mp a.property).1).2
  let f (i : ι) : Repeats (↥(fiber color C i)) (m i) :=
    ⟨fun a => w a.val-1,by
      calc
        _ = ∑ a : ↥(fiber color C i),w a.val := sum_congr rfl (fun a _ => by change w a.val-1+1 = w a.val; have := hp i a; omega)
        _ = _ := (fiber_sum C color w hz i).symm.trans (hm i)⟩
  refine ⟨⟨⟨C,hs⟩,f⟩,Subtype.ext ?_⟩
  funext a
  change expand (⟨⟨C,hs⟩,f⟩ : Multichain S color m) a=w a
  by_cases hc : a ∈ C
  · simp [expand,hc,f]
    have := (mem_filter.mp hc).2
    omega
  · simp [expand,hc,hz a hc]

def equiv (S : Finset (Finset α)) (color : α → ι) (m : ι → ℕ) :
    Multichain S color m ≃ Histogram S color m :=
  Equiv.ofBijective _ ⟨to_inj S color m,to_surj S color m⟩

end
end FlagHistogram

noncomputable section

open Finset YoungDiagram
namespace FlagTableauBridge


abbrev Tableau (n : ℕ) (μ : YoungDiagram) :=
  {T : SemistandardYoungTableau μ // ∀ i j, (i,j) ∈ μ → T i j < n}

instance finiteTableau (n : ℕ) (μ : YoungDiagram) : Finite (Tableau n μ) := by
  let f (T : Tableau n μ) (c : μ.cells) : Fin n := ⟨T.val c.val.1 c.val.2,
    T.property _ _ c.property⟩
  apply Finite.of_injective f
  intro S T h
  apply Subtype.ext
  apply SemistandardYoungTableau.ext
  intro i j
  by_cases hc : (i,j) ∈ μ
  · exact congrArg Fin.val (congrFun h ⟨(i,j),hc⟩)
  · rw [S.val.zeros hc, T.val.zeros hc]


def Horizontal (ν μ : YoungDiagram) : Prop :=
  ν ≤ μ ∧ ∀ i j, (i+1,j) ∈ μ → (i,j) ∈ ν

theorem horizontal_iff (ν μ : YoungDiagram) :
    Horizontal ν μ ↔ ∀ i, μ.rowLen (i+1) ≤ ν.rowLen i ∧ ν.rowLen i ≤ μ.rowLen i := by
  constructor
  · rintro ⟨hs, hh⟩ i
    constructor
    · by_contra! h
      exact (lt_irrefl _) (mem_iff_lt_rowLen.mp (hh i _ (mem_iff_lt_rowLen.mpr h)))
    · by_contra! h
      exact (lt_irrefl _) (mem_iff_lt_rowLen.mp (hs (mem_iff_lt_rowLen.mpr h)))
  · intro h
    constructor
    · rintro ⟨i,j⟩ hc
      exact mem_iff_lt_rowLen.mpr ((mem_iff_lt_rowLen.mp hc).trans_le (h i).2)
    · intro i j hc
      exact mem_iff_lt_rowLen.mpr ((mem_iff_lt_rowLen.mp hc).trans_le (h i).1)

abbrev Subshape (n : ℕ) (μ : YoungDiagram) :=
  {ν : YoungDiagram // Horizontal ν μ ∧ ν.rowLen n = 0}

instance finiteSubshape (n : ℕ) (μ : YoungDiagram) : Finite (Subshape n μ) := by
  let f (u : Subshape n μ) : μ.cells.powerset := ⟨u.val.cells,
    mem_powerset.mpr u.property.1.1⟩
  exact Finite.of_injective f (fun _ _ h => Subtype.ext (YoungDiagram.ext (congrArg Subtype.val h)))

noncomputable instance subshapeFintype (n : ℕ) (μ : YoungDiagram) : Fintype (Subshape n μ) :=
  Fintype.ofFinite _

private theorem entry_ge_row {μ : YoungDiagram} (T : SemistandardYoungTableau μ)
    (i j : ℕ) (hc : (i,j) ∈ μ) : i ≤ T i j := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    exact lt_of_le_of_lt (ih (μ.up_left_mem (Nat.le_succ _) le_rfl hc))
      (T.col_strict (Nat.lt_succ_self _) hc)

def trim {n : ℕ} {μ : YoungDiagram} (T : Tableau (n+1) μ) : YoungDiagram where
  cells := μ.cells.filter (fun c => T.val c.1 c.2 < n)
  isLowerSet := by
    rintro ⟨i,j⟩ ⟨p,q⟩ hab hc
    obtain ⟨hμ, hn⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨μ.up_left_mem hab.1 hab.2 hμ,
      ((T.val.col_weak hab.1 (μ.up_left_mem le_rfl hab.2 hμ)).trans
        (T.val.row_weak_of_le hab.2 hμ)).trans_lt hn⟩

@[simp] theorem mem_trim {n : ℕ} {μ : YoungDiagram} (T : Tableau (n+1) μ) (i j : ℕ) :
    (i,j) ∈ trim T ↔ (i,j) ∈ μ ∧ T.val i j < n := Finset.mem_filter

def trimmed {n : ℕ} {μ : YoungDiagram} (T : Tableau (n+1) μ) : Subshape n μ :=
  ⟨trim T, ⟨fun c h => (mem_trim T c.1 c.2).mp h |>.1, by
    intro i j h
    exact (mem_trim _ _ _).mpr ⟨μ.up_left_mem (Nat.le_succ _) le_rfl h,
      (T.val.col_strict (Nat.lt_succ_self i) h).trans_le (Nat.le_of_lt_succ (T.property _ _ h))⟩⟩, by
    apply Nat.eq_zero_of_not_pos
    intro h
    obtain ⟨hc, hn⟩ := (mem_trim T n 0).mp (mem_iff_lt_rowLen.mpr h)
    exact (not_lt_of_ge (entry_ge_row T.val n 0 hc)) hn⟩

private def smaller {n : ℕ} {μ : YoungDiagram} (ν : Subshape n μ) (T : Tableau (n+1) μ)
    (he : trimmed T = ν) : Tableau n ν.val :=
  ⟨{
    entry := fun i j => if (i,j) ∈ ν.val then T.val i j else 0
    row_weak' := by
      intro i j k hj hc
      rw [if_pos hc, if_pos (ν.val.up_left_mem le_rfl hj.le hc)]
      exact T.val.row_weak hj (ν.property.1.1 hc)
    col_strict' := by
      intro i k j hi hc
      rw [if_pos hc, if_pos (ν.val.up_left_mem hi.le le_rfl hc)]
      exact T.val.col_strict hi (ν.property.1.1 hc)
    zeros' := by intro i j h; simp [h]
  }, by
    intro i j hc
    change (if (i,j) ∈ ν.val then T.val i j else 0) < n
    rw [if_pos hc]
    have e : trim T = ν.val := congrArg Subtype.val he
    exact ((mem_trim T i j).mp (e ▸ hc)).2⟩

def enlarge {n : ℕ} {μ : YoungDiagram} (ν : Subshape n μ) (S : Tableau n ν.val) :
    Tableau (n+1) μ :=
  ⟨{
    entry := fun i j => if (i,j) ∈ ν.val then S.val i j else if (i,j) ∈ μ then n else 0
    row_weak' := by
      intro i j k hj hc
      by_cases h : (i,k) ∈ ν.val
      · rw [if_pos h, if_pos (ν.val.up_left_mem le_rfl hj.le h)]
        exact S.val.row_weak hj h
      · rw [if_neg h, if_pos hc]
        split_ifs with hl
        · exact (S.property _ _ hl).le
        · exact le_rfl
        · exact Nat.zero_le _
    col_strict' := by
      intro i k j hi hc
      have hleft : (i,j) ∈ ν.val :=
        ν.property.1.2 i j (μ.up_left_mem (Nat.succ_le_of_lt hi) le_rfl hc)
      rw [if_pos hleft]
      by_cases h : (k,j) ∈ ν.val
      · simpa [h] using S.val.col_strict hi h
      · simpa [h, hc] using S.property i j hleft
    zeros' := by
      intro i j hc
      have hn : (i,j) ∉ ν.val := fun h => hc (ν.property.1.1 h)
      simp [hc, hn]
  }, by
    intro i j hc
    change (if (i,j) ∈ ν.val then S.val i j else if (i,j) ∈ μ then n else 0) < n+1
    split_ifs with h
    · exact (S.property i j h).trans (Nat.lt_succ_self _)
    · omega⟩

@[simp] theorem trimmed_enlarge {n : ℕ} {μ : YoungDiagram} (ν : Subshape n μ)
    (S : Tableau n ν.val) : trimmed (enlarge ν S) = ν := by
  apply Subtype.ext
  apply SetLike.ext
  rintro ⟨i,j⟩
  change (i,j) ∈ trim (enlarge ν S) ↔ _
  rw [mem_trim]
  change (_ ∧ (if (i,j) ∈ ν.val then S.val i j else if (i,j) ∈ μ then n else 0) < n) ↔ _
  by_cases h : (i,j) ∈ ν.val
  · simp [h, ν.property.1.1 h, S.property i j h]
  · by_cases hμ : (i,j) ∈ μ <;> simp [h,hμ]

private def fiberEquiv {n : ℕ} {μ : YoungDiagram} (ν : Subshape n μ) :
    {T : Tableau (n+1) μ // trimmed T = ν} ≃ Tableau n ν.val where
  toFun T := smaller ν T.val T.property
  invFun S := ⟨enlarge ν S, trimmed_enlarge ν S⟩
  left_inv T := by
    apply Subtype.ext
    apply Subtype.ext
    apply SemistandardYoungTableau.ext
    intro i j
    have e : trim T.val = ν.val := congrArg Subtype.val T.property
    change (if (i,j) ∈ ν.val then (if (i,j) ∈ ν.val then T.val.val i j else 0)
      else if (i,j) ∈ μ then n else 0) = T.val.val i j
    by_cases h : (i,j) ∈ ν.val
    · simp [h]
    · by_cases hc : (i,j) ∈ μ
      · simp only [h, hc, ↓reduceIte]
        have hn : ¬T.val.val i j < n := fun hh => h (e ▸ (mem_trim _ _ _).mpr ⟨hc,hh⟩)
        have := T.val.property _ _ hc
        omega
      · simp [h,hc,T.val.val.zeros hc]
  right_inv S := by
    apply Subtype.ext
    apply SemistandardYoungTableau.ext
    intro i j
    change (if (i,j) ∈ ν.val then (if (i,j) ∈ ν.val then S.val i j else _) else 0) = S.val i j
    by_cases h : (i,j) ∈ ν.val <;> simp [h, S.val.zeros]


def branchEquiv (n : ℕ) (μ : YoungDiagram) :
    Tableau (n+1) μ ≃ (ν : Subshape n μ) × Tableau n ν.val :=
  (Equiv.sigmaFiberEquiv (trimmed (n:=n) (μ:=μ))).symm.trans
    (Equiv.sigmaCongrRight fiberEquiv)

theorem branch_count (n : ℕ) (μ : YoungDiagram) :
    Nat.card (Tableau (n+1) μ) = ∑ ν : Subshape n μ, Nat.card (Tableau n ν.val) := by
  rw [Nat.card_congr (branchEquiv n μ), Nat.card_sigma]


abbrev Rows (n : ℕ) (μ : YoungDiagram) :=
  (i : Fin n) → ↥(Icc (μ.rowLen (i.val+1)) (μ.rowLen i.val))

def rowAt {n : ℕ} {μ : YoungDiagram} (g : Rows n μ) (i : ℕ) : ℕ :=
  if h : i < n then (g ⟨i,h⟩).val else 0

private theorem rowAt_le {n : ℕ} {μ : YoungDiagram} (g : Rows n μ) (i : ℕ) :
    rowAt g i ≤ μ.rowLen i := by
  by_cases hi : i < n
  · simpa [rowAt, hi] using (mem_Icc.mp (g ⟨i,hi⟩).property).2
  · simp [rowAt, hi]

private theorem le_rowAt {n : ℕ} {μ : YoungDiagram} (hμ : μ.rowLen (n+1)=0)
    (g : Rows n μ) (i : ℕ) : μ.rowLen (i+1) ≤ rowAt g i := by
  by_cases hi : i < n
  · simpa [rowAt, hi] using (mem_Icc.mp (g ⟨i,hi⟩).property).1
  · have ha := μ.rowLen_anti (n+1) (i+1) (by omega)
    rw [hμ] at ha
    simpa [rowAt, hi] using ha

private theorem rowAt_anti {n : ℕ} {μ : YoungDiagram} (hμ : μ.rowLen (n+1)=0)
    (g : Rows n μ) : Antitone (rowAt g) := by
  intro i j h
  rcases lt_or_eq_of_le h with h | rfl
  · exact (rowAt_le g j).trans ((μ.rowLen_anti _ _ h).trans (le_rowAt hμ g i))
  · rfl

def rowShape {n : ℕ} {μ : YoungDiagram} (hμ : μ.rowLen (n+1)=0) (g : Rows n μ) :
    YoungDiagram where
  cells := μ.cells.filter (fun c => c.2 < rowAt g c.1)
  isLowerSet := by
    rintro ⟨i,j⟩ ⟨p,q⟩ h hc
    obtain ⟨hμ',hrow⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨μ.up_left_mem h.1 h.2 hμ',
      (lt_of_le_of_lt h.2 hrow).trans_le (rowAt_anti hμ g h.1)⟩

theorem rowShape_len {n : ℕ} {μ : YoungDiagram} (hμ : μ.rowLen (n+1)=0)
    (g : Rows n μ) (i : ℕ) : (rowShape hμ g).rowLen i = rowAt g i := by
  have he (j : ℕ) : j < (rowShape hμ g).rowLen i ↔ j < rowAt g i := by
    rw [← mem_iff_lt_rowLen]
    change ((i,j) ∈ μ.cells.filter _) ↔ _
    exact ⟨fun hh => (mem_filter.mp hh).2, fun hh =>
      mem_filter.mpr ⟨mem_iff_lt_rowLen.mpr (hh.trans_le (rowAt_le g i)),hh⟩⟩
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · exact (lt_irrefl _) ((he _).mpr h)
  · exact (lt_irrefl _) ((he _).mp h)

def rowEquiv {n : ℕ} {μ : YoungDiagram} (hμ : μ.rowLen (n+1)=0) :
    Subshape n μ ≃ Rows n μ where
  toFun ν i := ⟨ν.val.rowLen i.val, mem_Icc.mpr ((horizontal_iff _ _).mp ν.property.1 i.val)⟩
  invFun g := ⟨rowShape hμ g, (horizontal_iff _ _).mpr (fun i =>
      by rw [rowShape_len]; exact ⟨le_rowAt hμ g i,rowAt_le g i⟩),
      by simp [rowShape_len, rowAt]⟩
  left_inv ν := by
    apply Subtype.ext
    apply SetLike.ext
    rintro ⟨i,j⟩
    rw [mem_iff_lt_rowLen, mem_iff_lt_rowLen, rowShape_len]
    by_cases hi : i < n
    · simp [rowAt, hi]
    · have hn := ν.val.rowLen_anti n i (by omega)
      rw [ν.property.2] at hn
      simp [rowAt, hi, Nat.eq_zero_of_le_zero hn]
  right_inv g := by
    funext i
    apply Subtype.ext
    simp [rowShape_len, rowAt]

theorem branch_rows {n : ℕ} {μ : YoungDiagram} (hμ : μ.rowLen (n+1)=0) :
    Nat.card (Tableau (n+1) μ) = ∑ g : Rows n μ, Nat.card (Tableau n (rowShape hμ g)) := by
  rw [branch_count]
  rw [← (rowEquiv hμ).sum_comp (fun g => Nat.card (Tableau n (rowShape hμ g)))]
  apply sum_congr rfl
  intro ν _
  have h := congrArg Subtype.val ((rowEquiv hμ).left_inv ν)
  change rowShape hμ ((rowEquiv hμ) ν) = ν.val at h
  rw [h]



abbrev Word (n : ℕ) (μ : YoungDiagram) :=
  {c : Fin (μ.rowLen 0) → FlagColumns.Column n //
    (∀ j, (c j).val.card = μ.colLen j.val) ∧
    ∀ j k, j ≤ k → FlagColumns.Before (c j) (c k)}

private def colVal {μ : YoungDiagram} {n : ℕ} (T : Tableau n μ) (j : Fin (μ.rowLen 0)) :
    Fin (μ.colLen j.val) → Fin n :=
  fun i => ⟨T.val i.val j.val, T.property _ _ (mem_iff_lt_colLen.mpr i.isLt)⟩

private theorem colVal_mono {μ : YoungDiagram} {n : ℕ} (T : Tableau n μ) (j : Fin (μ.rowLen 0)) :
    StrictMono (colVal T j) :=
  fun _ b hab => T.val.col_strict hab (mem_iff_lt_colLen.mpr b.isLt)

private def colSet {μ : YoungDiagram} {n : ℕ} (T : Tableau n μ) (j : Fin (μ.rowLen 0)) :=
  univ.image (colVal T j)

private theorem colSet_card {μ : YoungDiagram} {n : ℕ} (T : Tableau n μ) (j : Fin (μ.rowLen 0)) :
    (colSet T j).card = μ.colLen j.val := by
  simp [colSet, card_image_of_injective _ (colVal_mono T j).injective]

def column {μ : YoungDiagram} {n : ℕ} (hμ : μ.rowLen n = 0) (T : Tableau (n+1) μ)
    (j : Fin (μ.rowLen 0)) : FlagColumns.Column (n+1) :=
  ⟨colSet T j, by
    rw [colSet_card]
    constructor
    · exact mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr j.isLt)
    · by_contra! hn
      have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (show n < μ.colLen j.val by omega))
      omega⟩

@[simp] theorem column_card {μ : YoungDiagram} {n : ℕ} (hμ : μ.rowLen n = 0)
    (T : Tableau (n+1) μ) (j : Fin (μ.rowLen 0)) :
    (column hμ T j).val.card = μ.colLen j.val := colSet_card T j

theorem entry_column {μ : YoungDiagram} {n : ℕ} (hμ : μ.rowLen n = 0)
    (T : Tableau (n+1) μ) (j : Fin (μ.rowLen 0)) (i : Fin (column hμ T j).val.card) :
    (FlagColumns.entries (column hμ T j) i).val = T.val i.val j.val := by
  have he : colVal T j = (colSet T j).orderEmbOfFin (colSet_card T j) :=
    Finset.orderEmbOfFin_unique _ (fun u => mem_image_of_mem _ (mem_univ u)) (colVal_mono T j)
  let u : Fin (μ.colLen j.val) := Fin.cast (column_card hμ T j) i
  have ho : ((colSet T j).orderEmbOfFin rfl) i = (colSet T j).orderEmbOfFin (colSet_card T j) u :=
    Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
  exact (congrArg Fin.val ho).trans (congrArg Fin.val (congrFun he u)).symm

def toWord {μ : YoungDiagram} {n : ℕ} (hμ : μ.rowLen n = 0)
    (T : Tableau (n+1) μ) : Word (n+1) μ :=
  ⟨column hμ T, column_card hμ T, by
    intro j k hj
    have hc : (column hμ T k).val.card ≤ (column hμ T j).val.card := by
      simpa using μ.colLen_anti j.val k.val hj
    refine ⟨hc, fun i => ?_⟩
    change (FlagColumns.entries _ _).val ≤ (FlagColumns.entries _ _).val
    rw [entry_column, entry_column]
    exact T.val.row_weak_of_le hj (mem_iff_lt_colLen.mpr (by simpa using i.isLt))⟩

private def wordEntry {μ : YoungDiagram} {n : ℕ} (w : Word n μ) (i j : ℕ)
    (h : (i,j) ∈ μ) : Fin n :=
  let c : Fin (μ.rowLen 0) := ⟨j, mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le _) le_rfl h)⟩
  FlagColumns.entries (w.val c) ⟨i, by rw [w.property.1]; exact mem_iff_lt_colLen.mp h⟩

def fromWord {μ : YoungDiagram} {n : ℕ} (w : Word n μ) : Tableau n μ :=
  ⟨{
    entry := fun i j => if h : (i,j) ∈ μ then (wordEntry w i j h).val else 0
    row_weak' := by
      intro i j k hj hc
      have hl := μ.up_left_mem le_rfl hj.le hc
      rw [dif_pos hl, dif_pos hc]
      let j' : Fin (μ.rowLen 0) := ⟨j, mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le _) le_rfl hl)⟩
      let k' : Fin (μ.rowLen 0) := ⟨k, mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le _) le_rfl hc)⟩
      obtain ⟨_,h⟩ := w.property.2 j' k' hj.le
      exact h ⟨i, by rw [w.property.1]; exact mem_iff_lt_colLen.mp hc⟩
    col_strict' := by
      intro i k j hi hc
      have hl := μ.up_left_mem hi.le le_rfl hc
      rw [dif_pos hl, dif_pos hc]
      apply (FlagColumns.entries _).strictMono
      exact hi
    zeros' := by intro i j h; simp [h]
  }, by
    intro i j h
    change (if h' : (i,j) ∈ μ then (wordEntry w i j h').val else 0) < n
    rw [dif_pos h]
    exact (wordEntry w i j h).isLt⟩

def wordEquiv {μ : YoungDiagram} {n : ℕ} (hμ : μ.rowLen n = 0) :
    Tableau (n+1) μ ≃ Word (n+1) μ where
  toFun := toWord hμ
  invFun := fromWord
  left_inv T := by
    apply Subtype.ext
    apply SemistandardYoungTableau.ext
    intro i j
    by_cases hc : (i,j) ∈ μ
    · change (if h : (i,j) ∈ μ then (wordEntry (toWord hμ T) i j h).val else 0) = _
      rw [dif_pos hc]
      exact entry_column hμ T _ _
    · exact ((fromWord _).val.zeros hc).trans (T.val.zeros hc).symm
  right_inv w := by
    apply Subtype.ext
    funext j
    apply Subtype.ext
    let c := (toWord hμ (fromWord w)).val j
    have hc : c.val.card = (w.val j).val.card :=
      (column_card hμ (fromWord w) j).trans (w.property.1 j).symm
    change c.val = (w.val j).val
    rw [← c.val.image_orderEmbOfFin_univ rfl, ← (w.val j).val.image_orderEmbOfFin_univ hc.symm]
    apply Finset.image_congr
    intro i _
    apply Fin.ext
    have he := entry_column hμ (fromWord w) j i
    have hm : (i.val,j.val) ∈ μ :=
      mem_iff_lt_colLen.mpr ((column_card hμ (fromWord w) j) ▸ i.isLt)
    change (FlagColumns.entries (column hμ (fromWord w) j) i).val = _
    rw [he]
    change (if h : (i.val,j.val) ∈ μ then (wordEntry w _ _ h).val else 0) = _
    rw [dif_pos hm]
    apply congrArg Fin.val
    exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl

theorem word_support {μ : YoungDiagram} {n : ℕ} (w : Word n μ) :
    univ.image w.val ∈ FlagColumns.supports n := by
  classical
  apply mem_filter.mpr
  refine ⟨mem_powerset.mpr (subset_univ _), ?_⟩
  intro a ha b hb
  obtain ⟨j,_,rfl⟩ := mem_image.mp ha
  obtain ⟨k,_,rfl⟩ := mem_image.mp hb
  rcases le_total j k with h | h
  · exact Or.inl (w.property.2 _ _ h)
  · exact Or.inr (w.property.2 _ _ h)

private theorem before_refl {n : ℕ} (a : FlagColumns.Column n) : FlagColumns.Before a a :=
  ⟨le_rfl, fun _ => le_rfl⟩

private theorem before_trans {n : ℕ} {a b c : FlagColumns.Column n}
    (h : FlagColumns.Before a b) (k : FlagColumns.Before b c) : FlagColumns.Before a c := by
  obtain ⟨ha,h⟩ := h
  obtain ⟨hb,k⟩ := k
  exact ⟨hb.trans ha, fun j => (h (Fin.castLE hb j)).trans (k j)⟩

private theorem before_antisymm {n : ℕ} {a b : FlagColumns.Column n}
    (h : FlagColumns.Before a b) (k : FlagColumns.Before b a) : a=b := by
  obtain ⟨ha,h⟩ := h
  obtain ⟨hb,k⟩ := k
  have eq := le_antisymm ha hb
  apply Subtype.ext
  rw [← a.val.image_orderEmbOfFin_univ rfl, ← b.val.image_orderEmbOfFin_univ eq]
  apply image_congr
  intro i _
  let j : Fin b.val.card := Fin.cast eq.symm i
  have hh := le_antisymm (h j) (k i)
  exact hh.trans (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl)

private theorem count_compat {α : Type*} (b₁ b₂ : BEq α) [@LawfulBEq α b₁] [@LawfulBEq α b₂]
    (a : α) (l : List α) : @List.count α b₁ a l = @List.count α b₂ a l := by
  have eqb : b₁ = b₂ := by
    rcases b₁ with ⟨f⟩
    rcases b₂ with ⟨g⟩
    congr 1
    funext x y
    apply Bool.eq_iff_iff.mpr
    exact (@beq_iff_eq α ⟨f⟩ _ x y).trans (@beq_iff_eq α ⟨g⟩ _ x y).symm
  cases eqb
  rfl

private theorem sorted_columns {n : ℕ} (w : FlagColumns.Column n → ℕ)
    (hc : (univ.filter (fun a => 0<w a)) ∈ FlagColumns.supports n) :
    ∃ l : List (FlagColumns.Column n), l.Pairwise FlagColumns.Before ∧ ∀ a, l.count a = w a := by
  classical
  let S := univ.filter (fun a => 0<w a)
  let R (a b : ↥S) := FlagColumns.Before a.val b.val
  let : IsTrans S R := ⟨fun _ _ _ => before_trans⟩
  let : Std.Antisymm R := ⟨fun _ _ h k => Subtype.ext (before_antisymm h k)⟩
  let : Std.Total R := ⟨fun a b => (mem_filter.mp hc).2 a.val a.property b.val b.property⟩
  let bag : Multiset S := ∑ a : S, Multiset.replicate (w a.val) a
  let l := bag.sort R
  refine ⟨l.map Subtype.val, List.pairwise_map.mpr (Multiset.pairwise_sort bag R), fun a => ?_⟩
  by_cases ha : 0<w a
  · let z : S := ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
    change (l.map Subtype.val).count z.val = _
    rw [List.count_map_of_injective _ _ Subtype.val_injective]
    trans Multiset.count z (l : Multiset S)
    · exact (count_compat _ (@instBEqOfDecidableEq S _) z l).trans (Multiset.coe_count z l).symm
    change Multiset.count z ((bag.sort R : List S) : Multiset S) = _
    rw [Multiset.sort_eq]
    change Multiset.count z (∑ c ∈ univ, Multiset.replicate (w c.val) c) = _
    have hsum (s : Finset S) : Multiset.count z (∑ c ∈ s, Multiset.replicate (w c.val) c) =
        ∑ c ∈ s, (if c=z then w c.val else 0) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert b s hb ih =>
        by_cases hz : b=z
        · subst b; simp [hb, ih]
        · simp [hb, ih, Multiset.count_replicate, hz, Ne.symm hz]
    simp [hsum, z]
  · have hn : a ∉ l.map Subtype.val := by
      intro h
      obtain ⟨c,_,he⟩ := List.mem_map.mp h
      exact ha (he ▸ (mem_filter.mp c.property).2)
    rw [List.count_eq_zero.mpr hn]
    omega

private theorem fiber_count {α ι : Type*} [Fintype α] [BEq α] [LawfulBEq α] [DecidableEq α] [DecidableEq ι]
    (l : List α) (f : α → ι) (i : ι) :
    (∑ a ∈ univ.filter (fun a => f a=i), l.count a) = (l.map f).count i := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.count_cons, sum_add_distrib, ih, beq_iff_eq]

private theorem count_fn {α : Type*} [DecidableEq α] {k : ℕ} (f : Fin k → α) (a : α) :
    (List.ofFn f).count a = (univ.filter (fun j => f j=a)).card := by
  classical
  have h (l : List α) : l.count a = (l.map (fun b => if b=a then 1 else 0)).sum := by
    induction l with
    | nil => simp
    | cons b l ih => simp [List.count_cons, beq_iff_eq, ih, add_comm]
  rw [h, List.map_ofFn, List.sum_ofFn]
  exact (Finset.sum_boole (R:=ℕ) (fun j : Fin k => f j = a) univ)

private def shapeColor {μ : YoungDiagram} {n : ℕ} (hμ : μ.rowLen n = 0)
    (j : Fin (μ.rowLen 0)) : Fin n :=
  ⟨μ.colLen j.val - 1, by
    have h : μ.colLen j.val ≤ n := by
      by_contra! hh
      have hw := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hh)
      omega
    have hpos : 0 < μ.colLen j.val := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr j.isLt)
    omega⟩

def gaps {n : ℕ} (μ : YoungDiagram) (i : Fin n) : ℕ :=
  μ.rowLen i.val - μ.rowLen (i.val+1)

private theorem shapeColor_count {μ : YoungDiagram} {n : ℕ} (hμ : μ.rowLen n=0) (i : Fin n) :
    (List.ofFn (shapeColor hμ)).count i = gaps μ i := by
  rw [count_fn]
  have char (j : Fin (μ.rowLen 0)) :
      shapeColor hμ j = i ↔ μ.rowLen (i.val+1) ≤ j.val ∧ j.val < μ.rowLen i.val := by
    have hpos : 0 < μ.colLen j.val := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr j.isLt)
    have h0 := @mem_iff_lt_rowLen μ i.val j.val |>.symm.trans (@mem_iff_lt_colLen μ i.val j.val)
    have h1 := @mem_iff_lt_rowLen μ (i.val+1) j.val |>.symm.trans (@mem_iff_lt_colLen μ (i.val+1) j.val)
    change (_ : Fin n) = _ ↔ _
    rw [Fin.ext_iff]
    change μ.colLen j.val - 1 = i.val ↔ _
    omega
  rw [gaps, ← Nat.card_Ico]
  apply Finset.card_bij (fun j _ => j.val)
  · intro j hj
    exact mem_Ico.mpr ((char j).mp (mem_filter.mp hj).2)
  · intro j _ k _ h
    exact Fin.ext h
  · intro a ha
    obtain ⟨hl,hu⟩ := mem_Ico.mp ha
    let j : Fin (μ.rowLen 0) := ⟨a, hu.trans_le (μ.rowLen_anti 0 _ (Nat.zero_le _))⟩
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,(char j).mpr ⟨hl,hu⟩⟩,rfl⟩

private theorem word_color {μ : YoungDiagram} {n : ℕ} (hμ : μ.rowLen n=0)
    (w : Word (n+1) μ) (j : Fin (μ.rowLen 0)) :
    FlagColumns.color (w.val j) = shapeColor hμ j := by
  apply Fin.ext
  change (w.val j).val.card-1 = μ.colLen j.val-1
  rw [w.property.1]

def toHistogram {μ : YoungDiagram} {n : ℕ} (hμ : μ.rowLen n=0)
    (w : Word (n+1) μ) : FlagHistogram.Histogram (FlagColumns.supports (n+1))
      FlagColumns.color (gaps μ) :=
  ⟨fun c => (List.ofFn w.val).count c, by
    have hs : univ.filter (fun a => 0<(List.ofFn w.val).count a) = univ.image w.val := by
      ext a
      simp [List.count_pos_iff, List.mem_ofFn]
    rw [hs]
    refine ⟨word_support w, fun i => ?_⟩
    rw [fiber_count (List.ofFn w.val) FlagColumns.color i, List.map_ofFn]
    simp only [Function.comp_def, word_color hμ w, shapeColor_count]⟩

private theorem hist_injective {μ : YoungDiagram} {n : ℕ} (hμ : μ.rowLen n=0) :
    Function.Injective (toHistogram hμ) := by
  intro w u h
  apply Subtype.ext
  apply List.ofFn_injective
  have ht (v : Word (n+1) μ) : (List.ofFn v.val).Pairwise FlagColumns.Before :=
    List.pairwise_ofFn.mpr (fun _ _ hi => v.property.2 _ _ hi.le)
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ => before_antisymm) (ht w) (ht u)
  exact List.perm_iff_count.mpr (congrFun (congrArg Subtype.val h))

private theorem hist_surjective {μ : YoungDiagram} {n : ℕ} (hμ : μ.rowLen n=0) :
    Function.Surjective (toHistogram hμ) := by
  classical
  intro w
  obtain ⟨l,hl,hcount⟩ := sorted_columns w.val w.property.1
  let colors := List.ofFn (shapeColor hμ)
  have hsort : (l.map FlagColumns.color) = colors := by
    apply List.Perm.eq_of_pairwise (le := fun a b : Fin n => b ≤ a)
      (fun _ _ _ _ h k => le_antisymm k h)
    · apply List.pairwise_map.mpr
      exact hl.imp (fun h => Nat.sub_le_sub_right (Exists.choose h) 1)
    · apply List.pairwise_ofFn.mpr
      intro j k hj
      exact Nat.sub_le_sub_right (μ.colLen_anti j.val k.val hj.le) 1
    · apply List.perm_iff_count.mpr
      intro i
      rw [← fiber_count, show colors = _ from rfl, shapeColor_count]
      exact (sum_congr rfl fun a _ => hcount a).trans (w.property.2 i)
  have hlen : l.length = μ.rowLen 0 := by simpa [colors] using congrArg List.length hsort
  let f (j : Fin (μ.rowLen 0)) := l.get (Fin.cast hlen.symm j)
  have hlist : List.ofFn f = l := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i h₁ h₂
      simp [f]
  have hecolor (j : Fin (μ.rowLen 0)) : FlagColumns.color (f j) = shapeColor hμ j := by
    have hmap := congrArg (List.map FlagColumns.color) hlist
    rw [List.map_ofFn] at hmap
    exact congrFun (List.ofFn_injective (hmap.trans hsort)) j
  have hw : ∀ j, (f j).val.card = μ.colLen j.val := by
    intro j
    have h := congrArg Fin.val (hecolor j)
    change (f j).val.card-1 = μ.colLen j.val-1 at h
    have := (f j).property.1
    have : 0 < μ.colLen j.val := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr j.isLt)
    omega
  let v : Word (n+1) μ := ⟨f,hw, by
    intro j k hj
    rcases lt_or_eq_of_le hj with hj | rfl
    · exact (List.pairwise_iff_get.mp hl) _ _ hj
    · exact before_refl _⟩
  refine ⟨v,Subtype.ext (funext (fun a => ?_))⟩
  change (List.ofFn f).count a = w.val a
  rw [hlist, hcount]

def histogramEquiv {μ : YoungDiagram} {n : ℕ} (hμ : μ.rowLen n=0) :
    Word (n+1) μ ≃ FlagHistogram.Histogram (FlagColumns.supports (n+1)) FlagColumns.color (gaps μ) :=
  Equiv.ofBijective (toHistogram hμ) ⟨hist_injective hμ,hist_surjective hμ⟩


def multichainEquiv {μ : YoungDiagram} {n : ℕ} (hμ : μ.rowLen n=0) :
    Tableau (n+1) μ ≃ FlagChains.Multichain (FlagColumns.supports (n+1)) FlagColumns.color (gaps μ) :=
  ((wordEquiv hμ).trans (histogramEquiv hμ)).trans (FlagHistogram.equiv _ _ _).symm


end FlagTableauBridge
end

namespace FlagDimension

open Finset YoungDiagram FlagTableauBridge


def shifted (n : ℕ) (μ : YoungDiagram) (i : Fin n) : ℤ := i.val - (μ.rowLen i.val : ℤ)

theorem shifted_strict (n : ℕ) (μ : YoungDiagram) : StrictMono (shifted n μ) := by
  intro i j hij
  have h := μ.rowLen_anti i j hij.le
  have h' : i.val < j.val := hij
  unfold shifted
  omega

def lower {n : ℕ} {μ : YoungDiagram} (g : Rows n μ) (i : Fin n) : ℤ :=
  i.val - ((g i).val : ℤ)

private theorem lower_mem {n : ℕ} {μ : YoungDiagram} (g : Rows n μ) :
    lower g ∈ FlagBranch.interlaces (shifted (n+1) μ) := by
  rw [FlagBranch.mem_interlaces]
  intro i
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp (g i).property
  simp only [shifted, lower, Fin.val_succ, Fin.val_castSucc]
  omega

noncomputable def rowsEquiv {n : ℕ} (μ : YoungDiagram) :
    Rows n μ ≃ ↥(FlagBranch.interlaces (shifted (n+1) μ)) where
  toFun g := ⟨lower g, lower_mem g⟩
  invFun y i := ⟨(i.val-y.val i).toNat, by
    have hh := FlagBranch.mem_interlaces.mp y.property i
    simp only [shifted, Fin.val_succ, Fin.val_castSucc] at hh
    apply mem_Icc.mpr
    omega⟩
  left_inv g := by
    funext i
    apply Subtype.ext
    simp [lower]
  right_inv y := by
    apply Subtype.ext
    funext i
    have hh := FlagBranch.mem_interlaces.mp y.property i
    simp only [shifted, Fin.val_succ, Fin.val_castSucc] at hh
    change (i.val:ℤ) - (((i.val:ℤ)-y.val i).toNat:ℤ) = y.val i
    omega

theorem lower_eq_shifted {n : ℕ} {μ : YoungDiagram} (hμ : μ.rowLen (n+1)=0)
    (g : Rows n μ) : lower g = shifted n (rowShape hμ g) := by
  funext i
  simp [shifted, lower, rowShape_len, rowAt]


theorem tableau_dimension {n : ℕ} (μ : YoungDiagram) (hμ : μ.rowLen n = 0) :
    (Nat.card (Tableau n μ) : ℚ) = FlagBranch.normalized (shifted n μ) := by
  classical
  induction n generalizing μ with
  | zero =>
    have noCell (i j : ℕ) : (i,j) ∉ μ := by
      have := μ.rowLen_anti 0 i (Nat.zero_le _)
      rw [mem_iff_lt_rowLen]
      omega
    let T : Tableau 0 μ := ⟨SemistandardYoungTableau.highestWeight μ,
      fun i j hc => (noCell i j hc).elim⟩
    let : Unique (Tableau 0 μ) := ⟨⟨T⟩, fun S => Subtype.ext (by
      apply SemistandardYoungTableau.ext
      intro i j
      change S.val i j = T.val i j
      rw [S.val.zeros (noCell i j), T.val.zeros (noCell i j)])⟩
    simp [FlagBranch.normalized]
  | succ n ih =>
    have hr (g : Rows n μ) : (rowShape hμ g).rowLen n = 0 := by simp [rowShape_len, rowAt]
    rw [branch_rows hμ, Nat.cast_sum,
      ← FlagBranch.branching _ (fun i => (shifted_strict (n+1) μ).monotone Fin.castSucc_lt_succ.le),
      ← sum_coe_sort (FlagBranch.interlaces _) FlagBranch.normalized,
      ← (rowsEquiv μ).sum_comp (fun y => FlagBranch.normalized y.val)]
    apply sum_congr rfl
    intro g _
    exact (ih _ (hr g)).trans (congrArg FlagBranch.normalized (lower_eq_shifted hμ g).symm)


def gaps (r : ℕ) (μ : YoungDiagram) (i : Fin r) : ℕ :=
  μ.rowLen i.val - μ.rowLen (i.val+1)

theorem sum_gaps {r : ℕ} (μ : YoungDiagram) (I : FlagWeyl.Interval r) :
    (∑ i ∈ FlagWeyl.cells I, (gaps r μ i : ℚ)) =
      (μ.rowLen I.val.1.val : ℚ) - μ.rowLen (I.val.2.val+1) := by
  let f (i : ℕ) : ℚ := μ.rowLen i
  let a := I.val.1.val
  let b := I.val.2.val
  have hab : a ≤ b := I.property
  have telesc (k : ℕ) : (∑ i ∈ range k, (f i - f (i+1))) = f 0 - f k := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; ring
  calc
    _ = ∑ i ∈ Icc I.val.1 I.val.2, (f i.val - f (i.val+1)) := by
      apply sum_congr rfl
      intro i _
      exact Nat.cast_sub (μ.rowLen_anti _ _ (Nat.le_succ i.val))
    _ = ∑ k ∈ Icc a b, (f k - f (k+1)) := by
      rw [← Fin.map_valEmbedding_Icc I.val.1 I.val.2, sum_map]
      rfl
    _ = _ := by
      have hi : Icc a b = Ico a (b+1) := by ext k; simp
      rw [hi, sum_Ico_eq_sub _ (by omega : a ≤ b+1), telesc, telesc]
      dsimp [a,b,f]
      ring

private abbrev Pair (r : ℕ) := {p : Fin (r+1) × Fin (r+1) // p.1 < p.2}

private def intervalPair (r : ℕ) : FlagWeyl.Interval r ≃ Pair r where
  toFun I := ⟨(I.val.1.castSucc, I.val.2.succ), by
    change I.val.1.val < I.val.2.val + 1; exact Nat.lt_succ_of_le I.property⟩
  invFun p := ⟨(⟨p.val.1.val, by have := p.val.2.isLt; have hp : p.val.1.val < p.val.2.val := p.property; omega⟩,
    ⟨p.val.2.val-1, by have := p.val.2.isLt; have hp : p.val.1.val < p.val.2.val := p.property; omega⟩), by
    change p.val.1.val ≤ p.val.2.val-1; have hp : p.val.1.val < p.val.2.val := p.property; omega⟩
  left_inv I := by apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp
  right_inv p := by
    have hp : p.val.1.val < p.val.2.val := p.property
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext
    · rfl
    · change p.val.2.val-1+1=p.val.2.val; omega

private theorem prod_pairs {r : ℕ} (f : Fin (r+1) → Fin (r+1) → ℚ) :
    (∏ i, ∏ j ∈ Ioi i, f i j) = ∏ p : Pair r, f p.val.1 p.val.2 := by
  classical
  let P (p : Fin (r+1) × Fin (r+1)) := p.1 < p.2
  let _ : Fintype (Subtype P) := inferInstanceAs (Fintype (Pair r))
  calc
    _ = ∏ p : Fin (r+1) × Fin (r+1), (if P p then f p.1 p.2 else 1) := by
      rw [Fintype.prod_prod_type]
      apply prod_congr rfl
      intro i _
      have h : Ioi i = univ.filter (fun j => i < j) := by ext; simp
      rw [h, prod_filter]
    _ = _ := by
      have h := Finset.prod_subtype (univ.filter P) (p := P) (F := inferInstance) (by simp) (fun p => f p.1 p.2)
      simpa only [prod_filter] using h

theorem normalized_weyl {r : ℕ} (μ : YoungDiagram) :
    FlagBranch.normalized (shifted (r+1) μ) = FlagWeyl.weyl (gaps r μ) := by
  classical
  rw [FlagBranch.normalized_pairProduct, prod_pairs, FlagWeyl.weyl]
  rw [← (intervalPair r).prod_comp]
  apply prod_congr rfl
  intro I _
  rw [sum_gaps, FlagWeyl.interval_length]
  have hil : I.val.1.val ≤ I.val.2.val := I.property
  rw [Nat.cast_sub (by omega : I.val.1.val ≤ I.val.2.val+1)]
  simp only [intervalPair, Equiv.coe_fn_mk, shifted, Fin.val_succ, Fin.val_castSucc, Int.cast_sub,
    Int.cast_natCast, Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_one]
  ring

theorem tableau_weyl {r : ℕ} (μ : YoungDiagram) (hμ : μ.rowLen (r+1) = 0) :
    (Nat.card (Tableau (r+1) μ) : ℚ) = FlagWeyl.weyl (gaps r μ) :=
  (tableau_dimension μ hμ).trans (normalized_weyl μ)

end FlagDimension

namespace FlagShape
open Finset YoungDiagram

def lengthAt {r : ℕ} (m : Fin r → ℕ) (i : ℕ) := ∑ j ∈ univ.filter (fun j : Fin r => i  ≤  j.val),m j

private theorem length_anti {r : ℕ} (m : Fin r → ℕ) : Antitone (lengthAt m) := by
  intro i j hij
  apply sum_le_sum_of_subset
  intro k hk
  exact mem_filter.mpr ⟨mem_univ _,hij.trans (mem_filter.mp hk).2⟩

private theorem length_zero {r : ℕ} (m : Fin r → ℕ) {i : ℕ} (h : r ≤ i) : lengthAt m i = 0 := by
  have h' (j : Fin r) : ¬i ≤ j.val := by have := j.isLt; omega
  simp [lengthAt,h']

def ofGaps {r : ℕ} (m : Fin r → ℕ) : YoungDiagram where
  cells := (range r ×ˢ range (lengthAt m 0)).filter (fun c => c.2 < lengthAt m c.1)
  isLowerSet := by
    rintro ⟨a,b⟩ ⟨c,d⟩ ⟨hca : c ≤ a,hdb : d ≤ b⟩ h
    simp only [mem_coe,mem_filter,mem_product,mem_range] at h ⊢
    exact ⟨⟨hca.trans_lt h.1.1,hdb.trans_lt h.1.2⟩,(hdb.trans_lt h.2).trans_le (length_anti m hca)⟩

theorem rowLen {r : ℕ} (m : Fin r → ℕ) (i : ℕ) : (ofGaps m).rowLen i = lengthAt m i := by
  apply eq_of_forall_lt_iff
  intro j
  rw [← mem_iff_lt_rowLen]
  change (i,j) ∈ ((range r ×ˢ range (lengthAt m 0)).filter (fun c => c.2 < lengthAt m c.1)) ↔ _
  simp only [mem_filter,mem_product,mem_range]
  refine ⟨And.right,fun h => ⟨⟨?_,h.trans_le (length_anti m (Nat.zero_le i))⟩,h⟩⟩
  by_contra! hh
  rw [length_zero m hh] at h
  omega

theorem bottom {r : ℕ} (m : Fin r → ℕ) : (ofGaps m).rowLen r = 0 := by
  rw [rowLen,length_zero m le_rfl]

theorem gaps {r : ℕ} (m : Fin r → ℕ) (i : Fin r) :
    (ofGaps m).rowLen i.val - (ofGaps m).rowLen (i.val+1) = m i := by
  simp only [rowLen,lengthAt]
  have eq : univ.filter (fun j : Fin r => i.val  ≤  j.val) =
      insert i (univ.filter (fun j : Fin r => i.val+1  ≤  j.val)) := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
    omega
  rw [eq,sum_insert (by simp),Nat.add_sub_cancel]

end FlagShape

namespace FlagAnswer
open Finset FlagColumns
noncomputable section







theorem tableau_count {r : ℕ} (m : Fin r → ℕ) :
    (Nat.card (FlagChains.Multichain (supports (r+1)) color m) : ℚ) = FlagWeyl.weyl m := by
  let μ := FlagShape.ofGaps m
  have hb : μ.rowLen r=0 := FlagShape.bottom m
  have hh := μ.rowLen_anti r (r+1) (by omega)
  have he : μ.rowLen (r+1)=0 := by omega
  have hm : FlagTableauBridge.gaps μ = m := funext (FlagShape.gaps m)
  have hd : FlagDimension.gaps r μ = m := funext (FlagShape.gaps m)
  have eq := Nat.card_congr (FlagTableauBridge.multichainEquiv hb)
  rw [hm] at eq
  rw [←eq,FlagDimension.tableau_weyl μ he,hd]

private theorem series_eq (r : ℕ) :
    series r = FlagChains.series (supports (r+1)) color := by
  ext d
  rw [FlagChains.coeff_series]
  change ⌊FlagWeyl.weyl (fun i => d i)⌋ = _
  rw [← tableau_count]
  simp

theorem decoration_coeff {r : ℕ} (d : Fin r →₀ ℕ) :
    (cleared r).coeff d =
      ∑ C ∈ supports (r+1),
        ∑ A : (i : Fin r) → Finset (Fin (power i - FlagChains.profile color C i)),
          if (∀ i, d i = FlagChains.profile color C i + (A i).card) then
            (-1:ℤ)^(∑ i, (A i).card) else 0 := by
  have hbound (C) (hC : C ∈ supports (r+1)) (i : Fin r) : FlagChains.profile color C i ≤ power i := by
    simpa only [FlagChains.profile,FlagChains.fiber,power,Nat.add_sub_add_right] using color_frequency hC i
  rw [cleared,series_eq,FlagChains.clear_series _ _ power hbound]
  refine (FlagChains.coeff_numerator (supports (r+1)) (color (n:=r+1)) power d).trans ?_
  apply sum_congr rfl
  intro C _
  apply sum_congr rfl
  intro A _
  by_cases h : ∀ i : Fin r, d i = FlagChains.profile color C i + (A i).card <;> simp [h]

end
end FlagAnswer

end OMA.S_mo_401213

open OMA.S_mo_401213
theorem OMA.solution : type_of% @OMA.S_mo_401213.main :=
  ⟨fun _ => FlagAnswer.tableau_count,fun _ => FlagAnswer.decoration_coeff⟩
