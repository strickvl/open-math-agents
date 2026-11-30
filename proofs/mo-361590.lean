import OMAStatements.S_mo_361590

namespace OMA.S_mo_361590

namespace SemidiskOpt
open Set Metric Finset
open scoped InnerProductSpace



variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem orientation_hull {S : Set E} {c : E} (h : Oriented S c) : Oriented (convexHull ℝ S) c := by
  obtain ⟨u,hu,hs⟩ := h
  let f := innerSL ℝ u
  have hsub : S ⊆ {x | f x ≤ f c} := by
    intro x hx
    simpa only [mem_ofPred_eq,f,innerSL_apply_apply,inner_sub_right,sub_nonpos] using hs x hx
  have hconv : Convex ℝ {x | f x ≤ f c} := convex_halfSpace_le f.toLinearMap.isLinear _
  have hh := convexHull_min hsub hconv
  refine ⟨u,hu,fun x hx => ?_⟩
  rw [inner_sub_right,sub_nonpos]
  exact hh hx

theorem oriented_not_interior {K : Set E} {c : E} (h : Oriented K c) : c ∉ interior K := by
  obtain ⟨u,hu,hs⟩ := h
  intro hc
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  let δ := ε/(2*‖u‖)
  have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hx : c + δ • u ∈ ball c ε := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
    dsimp [δ]
    field_simp
    nlinarith
  have ht := hs (c+δ • u) (hball hx)
  rw [add_sub_cancel_left,real_inner_smul_right,real_inner_self_eq_norm_sq] at ht
  exact (not_lt_of_ge ht) (mul_pos hδ (sq_pos_of_pos hnorm))

theorem boundary_oriented [CompleteSpace E] {K : Set E} (hK : Convex ℝ K)
    (hfull : (interior K).Nonempty) {b : E} (hb : b ∈ frontier K) : Oriented K b := by
  obtain ⟨f,hf,hle⟩ := geometric_hahn_banach_of_nonempty_interior_point hK hb.2 hfull
  let e := InnerProductSpace.toDual ℝ E
  refine ⟨e.symm f,?_,fun x hx => ?_⟩
  · intro hz
    exact hf (by simpa [e] using congrArg e hz)
  · rw [inner_sub_right]
    change ⟪(InnerProductSpace.toDual ℝ E).symm f,x⟫_ℝ -
      ⟪(InnerProductSpace.toDual ℝ E).symm f,b⟫_ℝ ≤ 0
    simpa only [InnerProductSpace.toDual_symm_apply,sub_nonpos] using hle x hx

theorem projection_dominates {K : Set E} (hK : Convex ℝ K) (_hclosed : IsClosed K)
    (hcomplete : IsComplete K) (hne : K.Nonempty) {c : E} (hc : Oriented K c) :
    ∃ b ∈ frontier K, Oriented K b ∧ ∀ x∈K, dist b x ≤ dist c x := by
  by_cases hcK : c∈K
  · exact ⟨c,⟨subset_closure hcK,oriented_not_interior hc⟩,hc,fun _ _ => le_rfl⟩
  obtain ⟨b,hb,he⟩ := exists_norm_eq_iInf_of_complete_convex hne hcomplete hK c
  have hcb : c-b ≠ 0 := fun h => hcK ((sub_eq_zero.mp h).symm ▸ hb)
  have hproj := (norm_eq_iInf_iff_real_inner_le_zero hK hb).mp he
  have hor : Oriented K b := ⟨c-b,hcb,hproj⟩
  refine ⟨b,⟨subset_closure hb,oriented_not_interior hor⟩,hor,fun x hx => ?_⟩
  have hh := norm_sub_sq_real (c-b) (x-b)
  rw [show c-b-(x-b) = c-x by abel] at hh
  rw [dist_comm b x,dist_eq_norm,dist_eq_norm]
  nlinarith [hproj x hx,sq_nonneg ‖c-b‖,norm_nonneg (x-b),norm_nonneg (c-x)]

theorem boundary_dominates [CompleteSpace E] (S : Finset E) (hne : S.Nonempty) {c : E}
    (hc : Oriented (S : Set E) c) :
    ∃ b ∈ frontier (convexHull ℝ (S : Set E)), Oriented (convexHull ℝ (S:Set E)) b ∧
      ∀ x∈(S:Set E), dist b x ≤ dist c x := by
  have hk := S.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨b,hb,hor,hle⟩ := projection_dominates (convex_convexHull ℝ _) hk.isClosed hk.isComplete
    ((show (S : Set E).Nonempty from hne).mono (subset_convexHull ℝ _)) (orientation_hull hc)
  exact ⟨b,hb,hor,fun x hx => hle x (subset_convexHull ℝ _ hx)⟩



private theorem optimum_from_support [CompleteSpace E] [NoncompactSpace E] (S : Finset E) (hne : S.Nonempty)
    (hsupport : ∀ b ∈ frontier (convexHull ℝ (S : Set E)), Oriented (convexHull ℝ (S:Set E)) b) :
    ∃ b ∈ frontier (convexHull ℝ (S : Set E)), Encloses (S : Set E) b (radius S hne b) ∧
      ∀ (c : E) (r : ℝ), Encloses (S : Set E) c r → radius S hne b ≤ r := by
  have hk := S.finite_toSet.isCompact_convexHull ℝ
  have hf : IsCompact (frontier (convexHull ℝ (S : Set E))) :=
    hk.of_isClosed_subset isClosed_frontier (fun _ hx => hk.isClosed.closure_eq ▸ (frontier_subset_closure hx))
  have hn := nonempty_frontier_iff.mpr ⟨(show (S : Set E).Nonempty from hne).mono (subset_convexHull ℝ _),hk.ne_univ⟩
  have hcont : Continuous (radius S hne) :=
    Continuous.finset_sup'_apply hne (fun x _ => (show Continuous (fun c : E => dist c x) by fun_prop))
  obtain ⟨b,hb,hmin⟩ := hf.exists_isMinOn hn hcont.continuousOn
  obtain ⟨u,hu,hbound⟩ := hsupport b hb
  refine ⟨b,hb,⟨⟨u,hu,fun x hx => hbound x (subset_convexHull ℝ _ hx)⟩,
    fun x hx => le_sup' (dist b) hx⟩,?_⟩
  intro c r hc
  obtain ⟨a,ha,_,hle⟩ := boundary_dominates S hne hc.1
  exact (hmin ha).trans (Finset.sup'_le hne (dist a) (fun x hx => (hle x hx).trans (hc.2 x hx)))

theorem exists_optimum [CompleteSpace E] [NoncompactSpace E] (S : Finset E) (hne : S.Nonempty)
    (hfull : (interior (convexHull ℝ (S : Set E))).Nonempty) :
    ∃ b ∈ frontier (convexHull ℝ (S : Set E)), Encloses (S : Set E) b (radius S hne b) ∧
      ∀ (c : E) (r : ℝ), Encloses (S : Set E) c r → radius S hne b ≤ r :=
  optimum_from_support S hne (fun _ hb => boundary_oriented (convex_convexHull ℝ _) hfull hb)

private theorem closed_oriented [ProperSpace E] (K : Set E) : IsClosed {c | Oriented K c} := by
  let P : Set (E × ↥(sphere (0:E) 1)) := {z | ∀ x∈K, ⟪(z.2.val:E),x-z.1⟫_ℝ ≤ 0}
  have hP : IsClosed P := by
    have eq : P = ⋂ x ∈ K, {z : E × ↥(sphere (0:E) 1) | ⟪(z.2.val:E),x-z.1⟫_ℝ ≤ 0} := by
      ext z; simp [P]
    rw [eq]
    exact isClosed_biInter (fun x _ => isClosed_le (by fun_prop) continuous_const)
  have hproj := isClosedMap_fst_of_compactSpace (X:=E) (Y:=↥(sphere (0:E) 1)) P hP
  have he : Prod.fst '' P = {c | Oriented K c} := by
    ext c
    constructor
    · rintro ⟨⟨v,u⟩,hp,rfl⟩
      refine ⟨u.val,?_,hp⟩
      have hh : ‖u.val‖=1 := by simp
      intro hz
      simp [hz] at hh
    · rintro ⟨u,hu,hs⟩
      have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
      let a : ↥(sphere (0:E) 1) := ⟨‖u‖⁻¹ • u, by simp [norm_smul,hn.ne']⟩
      refine ⟨(c,a),?_,rfl⟩
      intro x hx
      change ⟪‖u‖⁻¹ • u,x-c⟫_ℝ ≤ 0
      rw [real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hn.le) (hs x hx)
  rwa [he] at hproj

theorem oriented_of_not_interior [CompleteSpace E] [ProperSpace E] {K : Set E}
    (hK : Convex ℝ K) (hclosed : IsClosed K) (hne : K.Nonempty) {c : E}
    (hc : c ∉ interior K) : Oriented K c := by
  have hsub : Kᶜ ⊆ {x | Oriented K x} := by
    intro z hz
    obtain ⟨f,a,hfa,hfz⟩ := geometric_hahn_banach_closed_point hK hclosed hz
    let e := InnerProductSpace.toDual ℝ E
    have hneF : f ≠ 0 := by
      rintro rfl
      obtain ⟨k,hk⟩ := hne
      simpa using (hfa k hk).trans hfz
    refine ⟨e.symm f,fun h => hneF (by simpa [e] using congrArg e h),fun x hx => ?_⟩
    rw [inner_sub_right]
    change ⟪(InnerProductSpace.toDual ℝ E).symm f,x⟫_ℝ -
      ⟪(InnerProductSpace.toDual ℝ E).symm f,z⟫_ℝ ≤ 0
    simpa only [InnerProductSpace.toDual_symm_apply,sub_nonpos] using ((hfa x hx).trans hfz).le
  apply closure_minimal hsub (closed_oriented K)
  rw [closure_compl]
  exact hc

theorem center_iff (S : Finset Plane) (hne : S.Nonempty) (c : Plane) :
    Oriented (S : Set Plane) c ↔ c ∉ interior (convexHull ℝ (S : Set Plane)) := by
  refine ⟨fun h => oriented_not_interior (orientation_hull h),?_⟩
  intro hc
  obtain ⟨u,hu,hs⟩ := oriented_of_not_interior (convex_convexHull ℝ _)
    (S.finite_toSet.isCompact_convexHull ℝ).isClosed
    ((show (S:Set Plane).Nonempty from hne).mono (subset_convexHull ℝ _)) hc
  exact ⟨u,hu,fun x hx => hs x (subset_convexHull ℝ _ hx)⟩

theorem exists_optimum_plane (S : Finset Plane) (hne : S.Nonempty) :
    ∃ b ∈ frontier (convexHull ℝ (S : Set Plane)), Encloses (S : Set Plane) b (radius S hne b) ∧
      ∀ (c : Plane) (r : ℝ), Encloses (S : Set Plane) c r → radius S hne b ≤ r := by
  exact optimum_from_support S hne fun _ hb => oriented_of_not_interior (convex_convexHull ℝ _)
    (S.finite_toSet.isCompact_convexHull ℝ).isClosed
    ((show (S:Set Plane).Nonempty from hne).mono (subset_convexHull ℝ _)) hb.2

end SemidiskOpt

namespace ApertureBounds

open Finset



noncomputable def upperAngle (k : ℕ) (t : ℝ) : ℝ :=
  16 * ∑ i ∈ range (2*k+1), (-1:ℝ)^i * (t^(2*i+1) / ((2*i+1:ℕ):ℝ))



theorem angle_bounds {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ 1/2) (k : ℕ) :
    angle t ≤ upperAngle k t ∧ upperAngle k t - angle t ≤ error k*t^3 := by
  let a (i : ℕ) := t^(2*i+1)/((2*i+1:ℕ):ℝ)
  have hnorm : ‖t‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg h0]; linarith
  have hs := (Real.hasSum_arctan hnorm).tendsto_sum_nat
  have hseries : Filter.Tendsto (fun l => ∑ i ∈ range l, (-1:ℝ)^i * a i)
      Filter.atTop (nhds (Real.arctan t)) := by simpa only [a,mul_div_assoc] using hs
  have hanti : Antitone a := by
    intro i j hij
    dsimp only [a]
    calc
      _ ≤ t^(2*i+1)/((2*j+1:ℕ):ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_of_le_one h0 (by linarith) (by omega)) (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by exact_mod_cast (show 2*i+1 ≤ 2*j+1 by omega))
  have hu := hanti.tendsto_le_alternating_series hseries k
  have hl := hanti.alternating_series_le_tendsto hseries (k+1)
  rw [show 2*(k+1) = (2*k+1)+1 by ring, sum_range_succ] at hl
  simp only [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul,neg_one_mul] at hl
  have ha : a (2*k+1) ≤ (1/16:ℝ)^k*t^3 := by
    dsimp only [a]
    calc
      _ ≤ t^(2*(2*k+1)+1) := div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ 2*(2*k+1)+1 by omega))
      _ = (t^4)^k*t^3 := by rw [show 2*(2*k+1)+1 = 4*k+3 by ring,pow_add,pow_mul]
      _ ≤ _ := by
        have h4 := pow_le_pow_left₀ h0 ht 4
        norm_num at h4
        gcongr
  change 16*Real.arctan t ≤ 16*(∑ i ∈ range (2*k+1), (-1:ℝ)^i*a i) ∧
    16*(∑ i ∈ range (2*k+1), (-1:ℝ)^i*a i) - 16*Real.arctan t ≤ _
  unfold error
  constructor <;> linarith

theorem linear_le_angle {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ 1/2) : 8*t ≤ angle t := by
  have h := Real.sin_le (Real.arctan_nonneg.mpr h0)
  rw [Real.sin_arctan] at h
  have hq : Real.sqrt (1+t^2) ≤ 2 := by
    apply (Real.sqrt_le_iff).2
    constructor
    · norm_num
    · nlinarith [mul_nonneg (show 0≤1-t by linarith) (show 0≤1+t by linarith)]
  have h₂ : t/2 ≤ t/Real.sqrt (1+t^2) := div_le_div_of_nonneg_left h0 (by positivity) hq
  unfold angle
  linarith

private theorem cubic_le_sub_sin {x : ℝ} (hx : 0 ≤ x) (hπ : x ≤ Real.pi) :
    x^3/32 ≤ x-Real.sin x := by
  let f (y : ℝ) := y - Real.sin y - y^3/32
  have hm : MonotoneOn f (Set.Icc 0 Real.pi) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by dsimp [f]; fun_prop)
    · dsimp [f]; fun_prop
    intro y hy
    have hy' := interior_subset hy
    have hc := Real.cos_le_one_sub_mul_cos_sq (show |y| ≤ Real.pi by rw [abs_of_nonneg hy'.1]; exact hy'.2)
    have hcoef : 1/8 ≤ 2/Real.pi^2 := by
      apply (le_div_iff₀ (by positivity)).2
      nlinarith [mul_pos (show 0<4-Real.pi by linarith [Real.pi_lt_four])
        (show 0<4+Real.pi by positivity)]
    have hu := mul_le_mul_of_nonneg_right hcoef (sq_nonneg y)
    have hd : deriv f y = 1-Real.cos y-3*y^2/32 := by
      dsimp [f]
      simp (disch := fun_prop)
    rw [hd]
    nlinarith [sq_nonneg y]
  have h := hm (show 0 ∈ Set.Icc (0:ℝ) Real.pi from ⟨le_rfl,Real.pi_pos.le⟩) ⟨hx,hπ⟩ hx
  dsimp [f] at h
  simp only [Real.sin_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_div,sub_zero] at h
  linarith

theorem segment_area_lower {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ 1/2) :
    t^3 ≤ angle t - Real.sin (angle t) := by
  have ha := linear_le_angle h0 ht
  by_cases hπ : angle t ≤ Real.pi
  · have h := cubic_le_sub_sin (show 0≤angle t by linarith) hπ
    have hw := pow_le_pow_left₀ (show 0≤8*t by positivity) ha 3
    nlinarith [pow_nonneg h0 3]
  · have h := pow_le_pow_left₀ h0 ht 3
    norm_num at h
    linarith [Real.sin_le_one (angle t),Real.pi_gt_three]



theorem factor_bounds (s : ShapeCost) {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ 1/2)
    (hθ : angle t ≤ 2*Real.pi) (k : ℕ) :
    shapeFactor s t (angle t) ≤ shapeFactor s t (upperAngle k t) ∧
    shapeFactor s t (upperAngle k t) ≤ (1+error k)*shapeFactor s t (angle t) := by
  have ha := linear_le_angle h0 ht
  have hc : t^3 ≤ angle t := by
    have hw : t^3 ≤ t := by simpa using pow_le_pow_of_le_one h0 (show t≤1 by linarith) (show 1≤3 by decide)
    linarith
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi (show 0≤angle t/2 by linarith) (show angle t/2≤Real.pi by linarith)
  have hbase : t^3 ≤ shapeFactor s t (angle t) := by
    cases s <;> dsimp [shapeFactor]
    · exact hc
    · linarith
    · exact segment_area_lower h0 ht
    · linarith
  have hdiff : shapeFactor s t (upperAngle k t) - shapeFactor s t (angle t) =
      upperAngle k t - angle t := by cases s <;> dsimp [shapeFactor] <;> ring
  obtain ⟨h₁,h₂⟩ := angle_bounds h0 ht k
  have herr : 0 ≤ error k := by unfold error; positivity
  constructor
  · linarith
  · nlinarith [mul_le_mul_of_nonneg_left hbase herr]



theorem upperPolynomial_eval (k : ℕ) (t : ℝ) :
    (upperPolynomial k).eval₂ (algebraMap ℚ ℝ) t = upperAngle k t := by
  unfold upperPolynomial upperAngle
  rw [Polynomial.eval₂_finsetSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.eval₂_monomial]
  simp
  ring

theorem upperPolynomial_degree (k : ℕ) :
    (upperPolynomial k).natDegree ≤ 4*k+1 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  apply (Polynomial.natDegree_monomial_le _).trans
  have h := Finset.mem_range.mp hi
  omega

end ApertureBounds

namespace ApertureEncoding

open Real Polynomial

theorem denominator_pos (t : ℝ) (k : ℕ) : 0 < (1 + t ^ 2) ^ k := by positivity

theorem double_arctan (t : ℝ) :
    cos (2 * arctan t) = (1 - t^2) / (1 + t^2) ∧
    sin (2 * arctan t) = (2*t) / (1 + t^2) := by
  have hd : 1 + t^2 ≠ 0 := by positivity
  constructor
  · rw [cos_two_mul, cos_sq_arctan]
    field_simp
    ring
  · rw [sin_two_mul, ← tan_mul_cos (cos_arctan_pos t).ne', tan_arctan]
    calc
      2 * (t * cos (arctan t)) * cos (arctan t) =
        (2*t) * cos (arctan t)^2 := by ring
      _ = _ := by rw [cos_sq_arctan]; ring

theorem trig_rational (k : ℕ) (t : ℝ) :
    cos (2 * (k:ℝ) * arctan t) = peval t (numerators k).1 / (1+t^2)^k ∧
    sin (2 * (k:ℝ) * arctan t) = peval t (numerators k).2 / (1+t^2)^k := by
  induction k with
  | zero => simp [peval, numerators]
  | succ k ih =>
    have hangle : 2 * ((k+1:ℕ):ℝ) * arctan t =
        2 * (k:ℝ) * arctan t + 2 * arctan t := by push_cast; ring
    rw [hangle, cos_add, sin_add, ih.1, ih.2, (double_arctan t).1, (double_arctan t).2]
    cases hp : numerators k with
    | mk c s =>
      norm_num [numerators, hp, peval, pow_succ, div_mul_div_comm]
      constructor <;> ring

theorem angle_param {θ : ℝ} (hl : 0 ≤ θ) (hr : θ ≤ 2*π) :
    16 * arctan (tan (θ/16)) = θ := by
  rw [arctan_tan (by linarith [Real.pi_pos] : -(π/2) < θ/16)
      (by linarith [Real.pi_pos] : θ/16 < π/2)]
  ring

theorem aperture_domain (t : ℝ) :
    (0 ≤ 16 * arctan t ∧ 16 * arctan t ≤ 2 * π) ↔
      (0 ≤ t ∧ t^2 + 2*t ≤ 1) := by
  let r := tan (π/8)
  have har : arctan r = π/8 := arctan_tan (by linarith [pi_pos]) (by linarith [pi_pos])
  have hr : 0 ≤ r := arctan_nonneg.mp (har ▸ (by linarith [pi_pos] : 0 ≤ π/8))
  obtain ⟨hc, hs⟩ := double_arctan r
  rw [har, show 2*(π/8) = π/4 by ring, cos_pi_div_four] at hc
  rw [har, show 2*(π/8) = π/4 by ring, sin_pi_div_four] at hs
  have hrr := (div_left_inj' (by positivity : (1+r^2) ≠ 0)).mp (hc.symm.trans hs)
  have hequiv (ht : 0 ≤ t) : t ≤ r ↔ t^2+2*t ≤ 1 := by
    have hsquare := sq_le_sq₀ (by linarith : 0 ≤ t+1) (by linarith : 0 ≤ r+1)
    constructor
    · intro h
      have h2 := hsquare.2 (by linarith)
      nlinarith
    · intro h
      have h2 := hsquare.1 (by nlinarith)
      linarith
  constructor
  · rintro ⟨hl, hu⟩
    have ht := arctan_nonneg.mp (show 0 ≤ arctan t by linarith)
    refine ⟨ht, (hequiv ht).1 (arctan_le_arctan_iff.mp ?_)⟩
    rw [har]
    linarith
  · rintro ⟨ht,hq⟩
    have ha := arctan_mono ((hequiv ht).2 hq)
    rw [har] at ha
    exact ⟨by linarith [arctan_nonneg.mpr ht], by linarith⟩

theorem parameter_le_half {t : ℝ} (ht : t^2+2*t ≤ 1) : t ≤ 1/2 := by
  nlinarith [sq_nonneg t]

theorem aperture_trig (θ t : ℝ) (hθ : θ = 16 * arctan t) :
    cos (θ / 2) = peval t (numerators 4).1 / (1+t^2)^4 ∧
    sin (θ / 2) = peval t (numerators 4).2 / (1+t^2)^4 ∧
    sin θ = peval t (numerators 8).2 / (1+t^2)^8 := by
  obtain ⟨hc, hs⟩ := trig_rational 4 t
  have he := (trig_rational 8 t).2
  norm_num at hc hs he
  have hh : θ/2 = 8 * arctan t := by rw [hθ]; ring
  exact ⟨hh ▸ hc, hh ▸ hs, hθ ▸ he⟩

theorem sector_iff (z q D : ℝ) (hD : 0 ≤ D) :
    q * √D ≤ z ↔ sectorTest z q D := by
  have hs : (q * √D)^2 = q^2*D := by rw [mul_pow, sq_sqrt hD]
  unfold sectorTest
  rw [← hs]
  have hroot := sqrt_nonneg D
  constructor
  · intro h
    rcases le_total 0 q with hq | hq
    · have hw := mul_nonneg hq hroot
      exact Or.inl ⟨hq, hw.trans h, (sq_le_sq₀ hw (hw.trans h)).2 h⟩
    · refine Or.inr ⟨hq, ?_⟩
      rcases le_total 0 z with hz | hz
      · exact Or.inl hz
      · have hw := mul_nonpos_of_nonpos_of_nonneg hq hroot
        have hsq := (sq_le_sq₀ (neg_nonneg.mpr hz) (neg_nonneg.mpr hw)).2 (neg_le_neg h)
        exact Or.inr (by simpa using hsq)
  · rintro (⟨hq,hz,hsq⟩ | ⟨hq,hz | hsq⟩)
    · exact (sq_le_sq₀ (mul_nonneg hq hroot) hz).1 hsq
    · exact (mul_nonpos_of_nonpos_of_nonneg hq hroot).trans hz
    · have hw := mul_nonpos_of_nonpos_of_nonneg hq hroot
      by_cases hz : 0 ≤ z
      · exact hw.trans hz
      · have hsq' : (-z)^2 ≤ (-(q * √D))^2 := by simpa using hsq
        have hh := (sq_le_sq₀ (neg_nonneg.mpr (le_of_not_ge hz)) (neg_nonneg.mpr hw)).1 hsq'
        linarith

theorem sector_aperture_iff (θ t z D : ℝ) (hθ : θ = 16*arctan t) (hD : 0 ≤ D) :
    cos (θ/2) * √D ≤ z ↔
      sectorTest (z*(1+t^2)^4) (peval t (numerators 4).1) D := by
  rw [(aperture_trig θ t hθ).1, div_mul_eq_mul_div, div_le_iff₀ (denominator_pos t 4)]
  exact sector_iff _ _ _ hD


end ApertureEncoding

namespace Containers

open ApertureBounds























noncomputable def surrogate (k : ℕ) (s : ShapeCost) (p : Pose) : ℝ :=
  scale s p * shapeFactor s p.t (upperAngle k p.t)

def hasWidth (S : Finset Point) (w : ℝ) : Prop :=
  ∀ u v : ℝ, u^2+v^2=1 → ∃ x∈S, ∃ y∈S, w ≤ |u*(x.1-y.1)+v*(x.2-y.2)|

end Containers

namespace Containers





def widthDenom (a b c : Point) : ℝ :=
  1 + (|b.1-a.1| + |b.2-a.2|) + (|c.1-a.1| + |c.2-a.2|)

private theorem transverse_le (u v A B : ℝ) (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |u*B-v*A| ≤ |A| + |B| := by
  calc
    _ ≤ |u*B| + |v*A| := by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (u*B) (-(v*A))
    _ = |u| * |B| + |v| * |A| := by rw [abs_mul,abs_mul]
    _ ≤ 1*|B| + 1*|A| := by gcongr
    _ = _ := by ring

theorem triangle_width {S : Finset Point} {a b c : Point}
    (ha : a∈S) (hb : b∈S) (hc : c∈S) :
    hasWidth S (|detAt a b c| / widthDenom a b c) := by
  intro u v hunit
  let A := b.1-a.1
  let B := b.2-a.2
  let C := c.1-a.1
  let D := c.2-a.2
  let p := u*A+v*B
  let q := u*C+v*D
  let M := max |p| |q|
  have hM : 0 ≤ M := (abs_nonneg p).trans (le_max_left _ _)
  have hu : |u| ≤ 1 := le_of_pow_le_pow_left₀ two_ne_zero zero_le_one
    (by rw [sq_abs]; nlinarith [sq_nonneg v])
  have hv : |v| ≤ 1 := le_of_pow_le_pow_left₀ two_ne_zero zero_le_one
    (by rw [sq_abs]; nlinarith [sq_nonneg u])
  have hid : detAt a b c = p*(u*D-v*C)-q*(u*B-v*A) := by
    change A*D-B*C = _
    calc
      _ = (u^2+v^2)*(A*D-B*C) := by rw [hunit,one_mul]
      _ = _ := by dsimp [p,q]; ring
  have hden : 0 < widthDenom a b c := by unfold widthDenom; positivity
  have hw : |detAt a b c| / widthDenom a b c ≤ M := by
    apply (div_le_iff₀ hden).2
    calc
      _ = |p*(u*D-v*C)-q*(u*B-v*A)| := by rw [hid]
      _ ≤ |p| * |u*D-v*C| + |q| * |u*B-v*A| := by
        simpa only [sub_eq_add_neg, abs_neg, abs_mul] using
          abs_add_le (p*(u*D-v*C)) (-(q*(u*B-v*A)))
      _ ≤ M*(|C| + |D|)+M*(|A| + |B|) := add_le_add
        (mul_le_mul (le_max_left _ _) (transverse_le u v C D hu hv) (abs_nonneg _) hM)
        (mul_le_mul (le_max_right _ _) (transverse_le u v A B hu hv) (abs_nonneg _) hM)
      _ ≤ _ := by
        change _ ≤ M*(1+(|A| + |B|)+(|C| + |D|))
        linarith only [hM]
  rcases le_total |q| |p| with h | h
  · exact ⟨b,hb,a,ha,by simpa only [M, max_eq_left h] using hw⟩
  · exact ⟨c,hc,a,ha,by simpa only [M, max_eq_right h] using hw⟩

theorem exists_pos_width (S : Finset Point) (h : noncollinear S) :
    ∃ w, 0 < w ∧ hasWidth S w := by
  obtain ⟨a,ha,b,hb,c,hc,hdet⟩ := h
  refine ⟨_, div_pos (abs_pos.mpr hdet) ?_, triangle_width ha hb hc⟩
  unfold widthDenom
  positivity


end Containers

namespace Containers

open ApertureBounds

private theorem angle_upper_t {t : ℝ} (ht : 0 ≤ t) (h : t ≤ 1/2) : angle t ≤ 16*t := by
  have H := (angle_bounds ht h 0).1
  simpa [upperAngle] using H

private theorem axial_le_radius {a b r : ℝ} (hr : 0 ≤ r) (h : a^2+b^2 ≤ r^2) : |a| ≤ r := by
  apply (sq_le_sq₀ (abs_nonneg _) hr).mp
  rw [sq_abs]
  linarith [sq_nonneg b]

private theorem transverse_bound {a b r h : ℝ} (hr : 0 ≤ r) (hh : 0 ≤ h)
    (hD : a^2+b^2 ≤ r^2) (hz : Real.sqrt (a^2+b^2)*Real.cos h ≤ a) : |b| ≤ r*h := by
  let d := Real.sqrt (a^2+b^2)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have he : d^2 = a^2+b^2 := Real.sq_sqrt (by positivity)
  have hdr : d ≤ r := (sq_le_sq₀ hd hr).mp (he ▸ hD)
  have ha := axial_le_radius hd he.ge
  obtain ⟨hlo,hhi⟩ := abs_le.mp ha
  change d*Real.cos h ≤ a at hz
  have h₁ : d-a ≤ d*(h^2/2) := by
    nlinarith [mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x:=h)) hd]
  have h₂ : (d-a)*(d+a) ≤ (d*(h^2/2))*(2*d) :=
    mul_le_mul h₁ (show d+a ≤ 2*d by linarith) (by linarith) (by positivity)
  have h₃ : |b| ≤ d*h := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hd hh)).mp
    rw [sq_abs]
    nlinarith
  exact h₃.trans (mul_le_mul_of_nonneg_right hdr hh)

theorem sector_width {s : ShapeCost} {S : Finset Point} {p : Pose} {w : ℝ}
    (hS : hasWidth S w) (hf : feasible s S p) (hs : isSegment s = false) :
    w ≤ 16*p.radius*p.t := by
  obtain ⟨⟨hr,hunit,ht,hdom⟩,hall⟩ := hf
  have hθ := (ApertureEncoding.aperture_domain p.t).mpr ⟨ht,hdom⟩
  have hu := angle_upper_t ht (ApertureEncoding.parameter_le_half hdom)
  have hb (x) (hx : x ∈ S) : |transverse p x| ≤ p.radius*(angle p.t/2) := by
    obtain ⟨hD,hz⟩ := hall x hx
    apply transverse_bound hr (by change 0 ≤ (16*Real.arctan p.t)/2; linarith) hD
    simpa only [hs,Bool.false_eq_true,if_false,normSq] using hz
  obtain ⟨x,hx,y,hy,H⟩ := hS (-p.axis.2) p.axis.1 (by nlinarith)
  have hdiff : -p.axis.2*(x.1-y.1)+p.axis.1*(x.2-y.2) = transverse p x-transverse p y := by
    unfold transverse; ring
  rw [hdiff] at H
  have H' := H.trans (abs_sub _ _)
  have hm := mul_le_mul_of_nonneg_left hu hr
  nlinarith [hb x hx,hb y hy]

theorem segment_width {s : ShapeCost} {S : Finset Point} {p : Pose} {w : ℝ}
    (hS : hasWidth S w) (hf : feasible s S p) (hs : isSegment s = true) :
    w ≤ 32*p.radius*p.t^2 := by
  obtain ⟨⟨hr,hunit,ht,hdom⟩,hall⟩ := hf
  have ht' := ApertureEncoding.parameter_le_half hdom
  have ha := linear_le_angle ht ht'
  have hu := angle_upper_t ht ht'
  have h₂ := pow_le_pow_left₀ (show 0≤angle p.t by linarith) hu 2
  have hb (x) (hx : x ∈ S) : p.radius*Real.cos (angle p.t/2) ≤ axial p x ∧ axial p x ≤ p.radius := by
    obtain ⟨hD,hz⟩ := hall x hx
    exact ⟨by simpa only [hs,if_true] using hz,(le_abs_self _).trans (axial_le_radius hr hD)⟩
  obtain ⟨x,hx,y,hy,H⟩ := hS p.axis.1 p.axis.2 hunit
  have hdiff : p.axis.1*(x.1-y.1)+p.axis.2*(x.2-y.2) = axial p x-axial p y := by unfold axial; ring
  rw [hdiff] at H
  have hh : |axial p x-axial p y| ≤ p.radius-p.radius*Real.cos (angle p.t/2) := by
    rw [abs_le]
    constructor <;> linarith [(hb x hx).1,(hb x hx).2,(hb y hy).1,(hb y hy).2]
  have hcos : 1-Real.cos (angle p.t/2) ≤ 32*p.t^2 := by
    nlinarith [Real.one_sub_sq_div_two_le_cos (x:=angle p.t/2)]
  nlinarith [mul_le_mul_of_nonneg_left hcos hr]

theorem cost_lower {S : Finset Point} {w : ℝ} (hw : 0 < w) (hS : hasWidth S w)
    (s : ShapeCost) : ∃ β : ℝ, 0 < β ∧ ∀ p, feasible s S p → β ≤ cost s p := by
  refine ⟨if isArea s then w^2/2048 else w/4, ?_, ?_⟩
  · split <;> positivity
  intro p hp
  obtain ⟨hr,_,ht,hdom⟩ := hp.1
  have ht' := ApertureEncoding.parameter_le_half hdom
  have ht1 : p.t ≤ 1 := by linarith
  have ha := linear_le_angle ht ht'
  have hθ := (ApertureEncoding.aperture_domain p.t).mpr ⟨ht,hdom⟩
  change 0 ≤ angle p.t ∧ angle p.t ≤ 2*Real.pi at hθ
  have hsine := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ angle p.t/2 by linarith) (show angle p.t/2 ≤ Real.pi by linarith)
  cases s with
  | sectorArea =>
    have h := sector_width hS hp rfl
    have h₂ := pow_le_pow_left₀ hw.le h 2
    have hshape : p.t^2 ≤ angle p.t := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1)]
    have hmul := mul_le_mul_of_nonneg_left hshape (sq_nonneg p.radius)
    dsimp [cost,scale,isArea,shapeFactor]
    nlinarith [sq_nonneg w]
  | sectorPerimeter =>
    have h := sector_width hS hp rfl
    have htR := mul_le_mul_of_nonneg_left ht' hr
    dsimp [cost,scale,isArea,shapeFactor]
    nlinarith [mul_nonneg hr hθ.1]
  | segmentArea =>
    have h := segment_width hS hp rfl
    have h₂ := pow_le_pow_left₀ hw.le h 2
    have hshape : p.t^4 ≤ angle p.t-Real.sin (angle p.t) := by
      exact (pow_le_pow_of_le_one ht ht1 (show 3≤4 by decide)).trans (segment_area_lower ht ht')
    have hmul := mul_le_mul_of_nonneg_left hshape (sq_nonneg p.radius)
    dsimp [cost,scale,isArea,shapeFactor]
    nlinarith
  | segmentPerimeter =>
    have h := segment_width hS hp rfl
    have hbase : 8*p.t^2 ≤ angle p.t+2*Real.sin (angle p.t/2) := by
      nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1)]
    have hm := mul_le_mul_of_nonneg_left hbase hr
    dsimp [cost,scale,isArea,shapeFactor]
    nlinarith

end Containers

namespace Containers
open ApertureBounds ApertureEncoding
noncomputable section











theorem contains_iff (s : ShapeCost) (p : Pose) (x : Point) :
    contains s p x ↔ polyContains s p x := by
  have hd := denominator_pos p.t 4
  have hc := (aperture_trig (angle p.t) p.t rfl).1
  have hn : 0 ≤ normSq p x := by unfold normSq; positivity
  by_cases hs : isSegment s = true
  · simp only [contains,polyContains,hs,if_true,hc,← mul_div_assoc,div_le_iff₀ hd]
  · have hf : isSegment s=false := Bool.eq_false_iff.mpr hs
    simp only [contains,polyContains,hf,Bool.false_eq_true,if_false]
    rw [mul_comm (Real.sqrt _) _,sector_aperture_iff (angle p.t) p.t (axial p x) (normSq p x) rfl hn]

theorem poly_feasible_iff (s a : ShapeCost) (S : Finset Point) (p : Pose) :
    polyFeasible s a S p ↔ allowed s a p ∧ feasible a S p := by
  simp only [polyFeasible,feasible,contains_iff]

theorem cost_bounds (s : ShapeCost) {p : Pose} (hp : regularPose p) (k : ℕ) :
    cost s p ≤ polyValue k s p ∧ polyValue k s p ≤ (1+error k)*cost s p := by
  obtain ⟨hr,_,h₀,h₁⟩ := hp
  have hb := factor_bounds s h₀ (parameter_le_half h₁) ((aperture_domain _).2 ⟨h₀,h₁⟩).2 k
  have ht := aperture_trig (angle p.t) p.t rfl
  have hs : 0 ≤ scale s p := by unfold scale; split <;> positivity
  have heq : polyValue k s p = scale s p * shapeFactor s p.t (upperAngle k p.t) := by
    cases s <;> simp only [polyValue,shapeFactor,upperPolynomial_eval,ht.2.1,ht.2.2]
  rw [heq,cost]
  exact ⟨mul_le_mul_of_nonneg_left hb.1 hs,(mul_le_mul_of_nonneg_left hb.2 hs).trans_eq (by ring)⟩

theorem feasible_full_disk (s : ShapeCost) (S : Finset Point) : ∃ p, feasible s S p := by
  let R := ∑ x ∈ S, Real.sqrt (x.1^2+x.2^2)
  let t := Real.tan (2*Real.pi/16)
  let p : Pose := ⟨(0,0),(1,0),R,t⟩
  have ht : angle t = 2*Real.pi := angle_param (by positivity) le_rfl
  have hreg := (aperture_domain t).mp (show 0 ≤ angle t ∧ angle t ≤ 2*Real.pi by rw [ht]; exact ⟨by positivity,le_rfl⟩)
  have hr : 0≤R := by dsimp [R]; positivity
  refine ⟨p,⟨hr,by norm_num [p],hreg⟩,?_⟩
  intro x hx
  have hl : Real.sqrt (x.1^2+x.2^2) ≤ R :=
    Finset.single_le_sum (fun y _ => Real.sqrt_nonneg (y.1^2+y.2^2)) hx
  have hsq := Real.sq_sqrt (show 0≤x.1^2+x.2^2 by positivity)
  have hd := pow_le_pow_left₀ (Real.sqrt_nonneg _) hl 2
  have ha : |x.1| ≤ Real.sqrt (x.1^2+x.2^2) :=
    (Real.le_sqrt (abs_nonneg _) (by positivity)).2 (by rw [sq_abs]; nlinarith [sq_nonneg x.2])
  simp only [contains,normSq,axial,transverse,p,sub_zero,one_mul,zero_mul,add_zero,neg_zero,zero_add]
  rw [ht,show 2*Real.pi/2=Real.pi by ring,Real.cos_pi,mul_neg_one]
  refine ⟨by linarith,?_⟩
  split <;> linarith [(abs_le.mp ha).1]

private theorem precision (b : ℕ) :
    (1+error (b+2))^2 ≤ 1+(1/2:ℝ)^b := by
  have h1 : (1/16:ℝ)^b ≤ (1/2:ℝ)^b := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h2 : (1/16:ℝ)^b ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h3 : 0 ≤ (1/16:ℝ)^b := by positivity
  have he : error (b+2) = (1/16:ℝ)^b/16 := by rw [error,pow_add]; ring
  rw [he]
  nlinarith [mul_nonneg h3 (sub_nonneg.mpr h2)]

theorem near_optimal (s : ShapeCost) (S : Finset Point) (hS : noncollinear S) (bits : ℕ) :
    (∃ a p, certificate s S bits a p) ∧
    ∀ a p, certificate s S bits a p → allowed s a p ∧ feasible a S p ∧
      ∀ a' p', allowed s a' p' → feasible a' S p' →
        cost a p ≤ (1+(1/2:ℝ)^bits)*cost a' p' := by
  let k := bits+2
  obtain ⟨w,hw,hW⟩ := exists_pos_width S hS
  obtain ⟨β,hβ,hlo⟩ := cost_lower hw hW s
  obtain ⟨γ,hγ,hlo'⟩ := cost_lower hw hW .segmentPerimeter
  have lower {a : ShapeCost} {p : Pose} (ha : allowed s a p) (hp : feasible a S p) :
      min β γ ≤ cost a p := by
    rcases ha with h | ⟨_,h,_⟩
    · subst a; exact (min_le_left ..).trans (hlo p hp)
    · subst a; exact (min_le_right ..).trans (hlo' p hp)
  have he : 0 < error k := by unfold error; positivity
  constructor
  · let V : Set ℝ := {v | ∃ a p, polyFeasible s a S p ∧ polyValue k a p=v}
    have hn : V.Nonempty := by
      obtain ⟨p,hp⟩ := feasible_full_disk s S
      exact ⟨_,s,p,(poly_feasible_iff ..).mpr ⟨Or.inl rfl,hp⟩,rfl⟩
    have bound : min β γ ∈ lowerBounds V := by
      rintro _ ⟨a,p,hP,rfl⟩
      obtain ⟨ha,hp⟩ := (poly_feasible_iff ..).mp hP
      exact (lower ha hp).trans (cost_bounds a hp.1 k).1
    have hmin : 0 < sInf V := (lt_min hβ hγ).trans_le (le_csInf hn bound)
    obtain ⟨_,⟨a,p,hp,rfl⟩,hclose⟩ := exists_lt_of_csInf_lt hn
      (show sInf V < (1+error k)*sInf V by nlinarith [mul_pos he hmin])
    refine ⟨a,p,hp,fun a' p' hf => hclose.le.trans ?_⟩
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    exact csInf_le ⟨_,bound⟩ (show polyValue k a' p' ∈ V from ⟨a',p',hf,rfl⟩)
  · intro a p hc
    obtain ⟨hh,hc'⟩ := hc
    obtain ⟨ha,hf⟩ := (poly_feasible_iff ..).mp hh
    refine ⟨ha,hf,?_⟩
    intro a' p' ha' hf'
    have hcp := hc' a' p' ((poly_feasible_iff ..).mpr ⟨ha',hf'⟩)
    have hpos := (lt_min hβ hγ).le.trans (lower ha' hf')
    calc
      cost a p ≤ polyValue k a p := (cost_bounds a hf.1 k).1
      _ ≤ (1+error k)*polyValue k a' p' := hcp
      _ ≤ (1+error k)*((1+error k)*cost a' p') :=
        mul_le_mul_of_nonneg_left (cost_bounds a' hf'.1 k).2 (by linarith)
      _ = (1+error k)^2*cost a' p' := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (precision bits) hpos

end
end Containers

namespace Containers

open ApertureBounds

theorem radius_sublevel_bounded {S : Finset Point} {w C : ℝ}
    (hw : 0 < w) (hS : hasWidth S w) (s : ShapeCost) :
    ∃ R : ℝ, ∀ p, feasible s S p → cost s p ≤ C → p.radius ≤ R := by
  let R := match s with
    | .sectorArea => 4*C/w
    | .sectorPerimeter => C/2
    | .segmentArea => 131072*C^2/w^3
    | .segmentPerimeter => C^2/(2*w)
  refine ⟨R,?_⟩
  intro p hp hc
  obtain ⟨hr,_,ht,hdom⟩ := hp.1
  have ht' := ApertureEncoding.parameter_le_half hdom
  have ha := linear_le_angle ht ht'
  have hθ := (ApertureEncoding.aperture_domain p.t).mpr ⟨ht,hdom⟩
  change 0 ≤ angle p.t ∧ angle p.t ≤ 2*Real.pi at hθ
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ angle p.t/2 by linarith) (show angle p.t/2 ≤ Real.pi by linarith)
  cases s with
  | sectorArea =>
    have h := mul_le_mul_of_nonneg_left (sector_width hS hp rfl) hr
    have hg := mul_le_mul_of_nonneg_left ha (sq_nonneg p.radius)
    dsimp [cost,scale,isArea,shapeFactor] at hc
    change p.radius ≤ 4*C/w
    apply (le_div_iff₀ hw).2
    nlinarith
  | sectorPerimeter =>
    dsimp [cost,scale,isArea,shapeFactor] at hc
    change p.radius ≤ C/2
    nlinarith [mul_nonneg hr hθ.1]
  | segmentArea =>
    have h := pow_le_pow_left₀ hw.le (segment_width hS hp rfl) 3
    have h' := mul_le_mul_of_nonneg_left h hr
    have hg := mul_le_mul_of_nonneg_left (segment_area_lower ht ht') (sq_nonneg p.radius)
    dsimp [cost,scale,isArea,shapeFactor] at hc
    have hcost : p.radius^2*p.t^3 ≤ 2*C := by linarith
    have he := pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (pow_nonneg ht 3)) hcost 2
    change p.radius ≤ 131072*C^2/w^3
    apply (le_div_iff₀ (by positivity)).2
    nlinarith
  | segmentPerimeter =>
    have h := mul_le_mul_of_nonneg_left (segment_width hS hp rfl) hr
    have hg := mul_le_mul_of_nonneg_left (show 8*p.t ≤ angle p.t+2*Real.sin (angle p.t/2) by linarith) hr
    dsimp [cost,scale,isArea,shapeFactor] at hc
    have hcost : 8*p.radius*p.t ≤ C := by nlinarith
    have he := pow_le_pow_left₀ (show 0≤8*p.radius*p.t by positivity) hcost 2
    change p.radius ≤ C^2/(2*w)
    apply (le_div_iff₀ (by positivity)).2
    nlinarith

private abbrev V := Fin 6 → ℝ
private def poseOf (v : V) : Pose := ⟨(v 0,v 1),(v 2,v 3),v 4,v 5⟩
private def coords (p : Pose) : V := ![p.center.1,p.center.2,p.axis.1,p.axis.2,p.radius,p.t]

private theorem pose_coords (p : Pose) : poseOf (coords p) = p := rfl

private theorem feasible_closed (s : ShapeCost) (S : Finset Point) :
    IsClosed {z : V | feasible s S (poseOf z)} := by
  have hreg : IsClosed {z : V | regularPose (poseOf z)} := by
    dsimp only [regularPose,poseOf]
    simp only [Set.ofPred_and]
    apply IsClosed.inter
    · apply isClosed_le <;> fun_prop
    apply IsClosed.inter
    · apply isClosed_eq <;> fun_prop
    apply IsClosed.inter <;> apply isClosed_le <;> fun_prop
  have hpt (x : Point) : IsClosed {z : V | contains s (poseOf z) x} := by
    cases s <;> dsimp [contains,isSegment,normSq,axial,transverse,angle,poseOf] <;>
      rw [Set.ofPred_and] <;> apply IsClosed.inter <;> apply isClosed_le <;> fun_prop
  have he : {z : V | feasible s S (poseOf z)} = {z | regularPose (poseOf z)} ∩
      ⋂ x ∈ S, {z | contains s (poseOf z) x} := by ext; simp [feasible]
  rw [he]
  exact hreg.inter (isClosed_biInter (fun x _ => hpt x))

private theorem cost_cont (s : ShapeCost) : Continuous (fun z : V => cost s (poseOf z)) := by
  cases s <;> dsimp [cost,scale,isArea,shapeFactor,angle,poseOf] <;> fun_prop

private theorem coords_bound {S : Finset Point} {a : Point} (ha : a ∈ S)
    {s : ShapeCost} {p : Pose} (hf : feasible s S p) {R : ℝ} (hR : p.radius ≤ R) :
    ∀ i, |coords p i| ≤ |a.1|+|a.2|+max 1 R := by
  obtain ⟨hr,hunit,ht,hdom⟩ := hf.1
  have hD := (hf.2 a ha).1
  have he : normSq p a = (a.1-p.center.1)^2+(a.2-p.center.2)^2 := by
    calc
      _ = (p.axis.1^2+p.axis.2^2)*((a.1-p.center.1)^2+(a.2-p.center.2)^2) := by
        unfold normSq axial transverse; ring
      _ = _ := by rw [hunit,one_mul]
  rw [he] at hD
  have hb {u v L : ℝ} (hL : 0≤L) (h : u^2+v^2≤L^2) : |u| ≤ L ∧ |v| ≤ L := by
    constructor <;> apply (sq_le_sq₀ (abs_nonneg _) hL).mp <;> rw [sq_abs] <;> nlinarith [sq_nonneg u,sq_nonneg v]
  obtain ⟨h₁,h₂⟩ := hb hr hD
  obtain ⟨h₃,h₄⟩ := hb (L:=1) (by norm_num) (by nlinarith : p.axis.1^2+p.axis.2^2≤(1:ℝ)^2)
  have hc₁ := abs_sub a.1 (a.1-p.center.1)
  have hc₂ := abs_sub a.2 (a.2-p.center.2)
  rw [sub_sub_cancel] at hc₁ hc₂
  have h₅ := abs_of_nonneg hr
  have h₆ := ApertureEncoding.parameter_le_half hdom
  have b₁ := le_max_left (1:ℝ) R
  have b₂ := le_max_right (1:ℝ) R
  have := abs_nonneg a.1
  have := abs_nonneg a.2
  intro i
  fin_cases i <;> dsimp [coords] <;> first | linarith | (rw [abs_of_nonneg ht];linarith)

private theorem attains_restricted (s : ShapeCost) (S : Finset Point) (hS : noncollinear S)
    (F : Pose → ℝ) (hcont : Continuous (fun z : V => F (poseOf z)))
    (hlo : ∀ p, feasible s S p → cost s p ≤ F p)
    (D : Pose → Prop) (hD : IsClosed {z : V | D (poseOf z)})
    (hne : ∃ p, feasible s S p ∧ D p) :
    ∃ p, (feasible s S p ∧ D p) ∧ ∀ q, feasible s S q → D q → F p ≤ F q := by
  obtain ⟨w,hw,hwidth⟩ := exists_pos_width S hS
  obtain ⟨a,ha,_⟩ := hS
  obtain ⟨p₀,h₀,hd₀⟩ := hne
  obtain ⟨R,hR⟩ := radius_sublevel_bounded (C:=F p₀) hw hwidth s
  let B := |a.1|+|a.2|+max 1 R
  let K := Set.Icc (fun _ : Fin 6 => -B) (fun _ : Fin 6 => B) ∩
    ({z : V | feasible s S (poseOf z)} ∩ {z : V | D (poseOf z)})
  have hcompact : IsCompact K := isCompact_Icc.inter_right ((feasible_closed s S).inter hD)
  have hmem (q : Pose) (hq : feasible s S q) (hd : D q) (hc : F q ≤ F p₀) : coords q ∈ K := by
    have hb := coords_bound ha hq (hR q hq ((hlo q hq).trans hc))
    exact ⟨⟨fun i => (abs_le.mp (hb i)).1,fun i => (abs_le.mp (hb i)).2⟩,hq,hd⟩
  have hm₀ := hmem p₀ h₀ hd₀ le_rfl
  obtain ⟨v,hv,hvmin⟩ := hcompact.exists_isMinOn ⟨_,hm₀⟩ hcont.continuousOn
  refine ⟨poseOf v,hv.2,?_⟩
  intro q hq hqD
  rcases le_total (F q) (F p₀) with h | h
  · exact hvmin (hmem q hq hqD h)
  · exact (show F (poseOf v) ≤ F p₀ from hvmin hm₀).trans h

private theorem attains_fixed (s : ShapeCost) (S : Finset Point) (hS : noncollinear S)
    (F : Pose → ℝ) (hcont : Continuous (fun z : V => F (poseOf z)))
    (hlo : ∀ p, feasible s S p → cost s p ≤ F p) :
    ∃ p, feasible s S p ∧ ∀ q, feasible s S q → F p ≤ F q := by
  obtain ⟨p,hp,hmin⟩ := attains_restricted s S hS F hcont hlo (fun _ => True) isClosed_univ
      ((feasible_full_disk s S).imp (fun _ h => ⟨h,trivial⟩))
  exact ⟨p,hp.1,fun q hq => hmin q hq trivial⟩

theorem cost_attains (s : ShapeCost) (S : Finset Point) (hS : noncollinear S) :
    ∃ p, feasible s S p ∧ ∀ q, feasible s S q → cost s p ≤ cost s q :=
  attains_fixed s S hS (cost s) (cost_cont s) (fun _ _ => le_rfl)

private theorem attains_allowed (s : ShapeCost) (S : Finset Point) (hS : noncollinear S)
    (F : ShapeCost → Pose → ℝ) (hcont : ∀ a, Continuous (fun z : V => F a (poseOf z)))
    (hlo : ∀ a p, feasible a S p → cost a p ≤ F a p) :
    ∃ a p, (allowed s a p ∧ feasible a S p) ∧
      ∀ a' q, allowed s a' q → feasible a' S q → F a p ≤ F a' q := by
  obtain ⟨p,hp,hmin⟩ := attains_fixed s S hS (F s) (hcont s) (hlo s)
  let t := ShapeCost.segmentPerimeter
  let D := fun q : Pose => s = .sectorPerimeter ∧ q.t^2+2*q.t=1
  by_cases h : ∃ q, feasible t S q ∧ D q
  · have hclosed : IsClosed {z : V | D (poseOf z)} := by
      by_cases hs : s = .sectorPerimeter
      · simp only [D,hs,true_and,poseOf]
        apply isClosed_eq <;> fun_prop
      · simp [D,hs]
    obtain ⟨q,⟨hq,hD⟩,hh⟩ := attains_restricted t S hS (F t) (hcont t) (hlo t) D hclosed h
    rcases le_total (F s p) (F t q) with hle | hle
    · refine ⟨s,p,⟨Or.inl rfl,hp⟩,?_⟩
      intro a' q' ha' hf'
      rcases ha' with rfl | ⟨hs,rfl,ht⟩
      · exact hmin _ hf'
      · exact hle.trans (hh _ hf' ⟨hs,ht⟩)
    · refine ⟨t,q,⟨Or.inr ⟨hD.1,rfl,hD.2⟩,hq⟩,?_⟩
      intro a' q' ha' hf'
      rcases ha' with rfl | ⟨hs,rfl,ht⟩
      · exact hle.trans (hmin _ hf')
      · exact hh _ hf' ⟨hs,ht⟩
  · refine ⟨s,p,⟨Or.inl rfl,hp⟩,?_⟩
    intro a' q ha' hf'
    rcases ha' with rfl | ⟨hs,rfl,ht⟩
    · exact hmin _ hf'
    · exact (h ⟨q,hf',hs,ht⟩).elim

theorem cost_attains_allowed (s : ShapeCost) (S : Finset Point) (hS : noncollinear S) :
    ∃ a p, (allowed s a p ∧ feasible a S p) ∧
      ∀ a' q, allowed s a' q → feasible a' S q → cost a p ≤ cost a' q :=
  attains_allowed s S hS cost cost_cont (fun _ _ _ => le_rfl)

theorem poly_attains_allowed (k : ℕ) (s : ShapeCost) (S : Finset Point) (hS : noncollinear S) :
    ∃ a p, polyFeasible s a S p ∧ ∀ a' q, polyFeasible s a' S q → polyValue k a p ≤ polyValue k a' q := by
  have hcont (a : ShapeCost) : Continuous (fun z : V => polyValue k a (poseOf z)) := by
    simp only [polyValue,scale,poseOf,ApertureBounds.upperPolynomial_eval]
    cases a <;> dsimp [isArea,ApertureBounds.upperAngle,ApertureEncoding.peval] <;> fun_prop (disch := (first | positivity | (intro z; positivity)))
  obtain ⟨a,p,hp,hm⟩ := attains_allowed s S hS (polyValue k) hcont (fun a p hp => (cost_bounds a hp.1 k).1)
  exact ⟨a,p,(poly_feasible_iff ..).2 hp,fun a' q hq => hm a' q ((poly_feasible_iff ..).1 hq).1 ((poly_feasible_iff ..).1 hq).2⟩

end Containers
end OMA.S_mo_361590

open OMA.S_mo_361590

theorem OMA.solution : type_of% @OMA.S_mo_361590.main := by
  exact ⟨SemidiskOpt.exists_optimum_plane,SemidiskOpt.center_iff,Containers.cost_attains_allowed,
    Containers.poly_attains_allowed,Containers.near_optimal,ApertureBounds.upperPolynomial_degree⟩
