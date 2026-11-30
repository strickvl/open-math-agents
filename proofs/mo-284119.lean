import OMAStatements.S_mo_284119

namespace OMA.S_mo_284119

namespace DiskCDF
open Real Set

noncomputable def rho (r x : ℝ) := sqrt (1-(r*sin x)^2)+r*cos x



private theorem root_pos {r : ℝ} (hr : 0≤r) (hr1 : r<1) (x : ℝ) : 0 < 1-(r*sin x)^2 := by
  have h := abs_mul r (sin x)
  have ha : |r*sin x| < 1 := by rw [h,abs_of_nonneg hr]; exact (mul_le_of_le_one_right hr (abs_sin_le_one x)).trans_lt hr1
  have hs := (sq_lt_sq₀ (abs_nonneg _) (zero_le_one' ℝ)).mpr ha
  rw [sq_abs] at hs
  nlinarith

private theorem cap_deriv {v : ℝ} (hv : 0 < 1-v^2) : HasDerivAt cap (sqrt (1-v^2)) v := by
  have hr := Real.sqrt_pos.mpr hv
  have hs := Real.sq_sqrt hv.le
  have hA := Real.hasDerivAt_arcsin (x:=v) (by intro he; subst v; norm_num at hv)
    (by intro he; subst v; norm_num at hv)
  have hB := ((hasDerivAt_const v (1:ℝ)).sub ((hasDerivAt_id v).pow 2)).sqrt hv.ne'
  have H := (((hasDerivAt_id v).mul hB).add hA).div_const 2
  apply H.congr_deriv
  change (1*sqrt (1-v^2) + v*((0-(2:ℝ)*v^1*1)/(2*sqrt (1-v^2)))+1/sqrt (1-v^2))/2 = _
  field_simp [hr.ne']
  nlinarith

theorem angle_deriv {r : ℝ} (hr : 0≤r) (hu : r<1) (x : ℝ) :
    HasDerivAt (F r) ((rho r x)^2/2) x := by
  have ha := (Real.hasDerivAt_sin x).const_mul r
  have hc := (cap_deriv (root_pos hr hu x)).comp x ha
  have ht := (((Real.hasDerivAt_sin x).mul (Real.hasDerivAt_cos x)).const_mul (r^2)).div_const 2
  have H := (((hasDerivAt_id x).div_const 2).add ht).add hc
  apply H.congr_deriv
  unfold rho
  nlinarith [Real.sq_sqrt (root_pos hr hu x).le]

theorem radius_deriv {r : ℝ} (hr : 0≤r) (hu : r<1) (x : ℝ) :
    HasDerivAt (fun s => F s x) (sin x*rho r x) r := by
  have hc := (cap_deriv (root_pos hr hu x)).comp r ((hasDerivAt_id r).mul_const (sin x))
  have ht := (((hasDerivAt_id r).pow 2).mul_const (sin x*cos x)).div_const 2
  have H := ((hasDerivAt_const r (x/2)).add ht).add hc
  apply H.congr_deriv
  change 0+2*r^1*1*(sin x*cos x)/2 + sqrt (1-(r*sin x)^2)*(1*sin x) = _
  unfold rho
  ring

theorem F_integral {r : ℝ} (hr : 0≤r) (hu : r<1) (x : ℝ) :
    F r x = (1/2)*∫ u in (0:ℝ)..x, (rho r u)^2 := by
  have cont : Continuous (fun u => rho r u^2/2) := by unfold rho; fun_prop
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u (_ : u ∈ uIcc (0:ℝ) x) => angle_deriv hr hu u) (cont.intervalIntegrable 0 x)
  rw [intervalIntegral.integral_div] at H
  simp [F,cap] at H ⊢
  linarith

theorem rho_pos {r : ℝ} (hr : 0≤r) (hu : r<1) (x : ℝ) : 0<rho r x := by
  have hv := root_pos hr hu x
  have h := Real.sq_sqrt hv.le
  have hpos := Real.sqrt_pos.mpr hv
  have hg := congrArg (fun z : ℝ => r^2*z) (Real.sin_sq_add_cos_sq x)
  have hsq : (r*cos x)^2 < (sqrt (1-(r*sin x)^2))^2 := by
    nlinarith [mul_pos (show 0<1+r by linarith) (show 0<1-r by linarith)]
  have ha : |r*cos x| < sqrt (1-(r*sin x)^2) := (sq_lt_sq₀ (abs_nonneg _) hpos.le).mp (by rwa [sq_abs])
  unfold rho
  linarith [neg_le_abs (r*cos x)]

theorem F_cont : Continuous (fun p : ℝ×ℝ => F p.1 p.2) := by unfold F cap; fun_prop

theorem radial_strict {x : ℝ} (hx : 0<x) (hx' : x<π) :
    StrictMonoOn (fun r => F r x) (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..) (F_cont.comp (continuous_id.prodMk (continuous_const (y:=x)))).continuousOn
  intro r hr
  rw [interior_Icc] at hr
  change 0 < deriv (fun s => F s x) r
  rw [(radius_deriv hr.1.le hr.2 x).deriv]
  exact mul_pos (sin_pos_of_pos_of_lt_pi hx hx') (rho_pos hr.1.le hr.2 x)

@[simp] theorem F_zero (r : ℝ) : F r 0 = 0 := by simp [F,cap]
@[simp] theorem F_pi (r : ℝ) : F r π = π/2 := by simp [F,cap]
@[simp] theorem F_zero_radius (x : ℝ) : F 0 x = x/2 := by simp [F,cap]

theorem F_integral_closed {r : ℝ} (hr : 0≤r) (hu : r≤1) (x : ℝ) :
    F r x = (1/2)*∫ u in (0:ℝ)..x, (rho r u)^2 := by
  have hI : Continuous (fun s : ℝ => ∫ u in (0:ℝ)..x, (rho s u)^2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f:=fun s u => (rho s u)^2)
      (by unfold Function.uncurry rho; fun_prop) 0 x
  have hclosed : IsClosed {s : ℝ | F s x = (1/2)*∫ u in (0:ℝ)..x, (rho s u)^2} :=
    isClosed_eq (by unfold F cap; fun_prop) (continuous_const.mul hI)
  have h := hclosed.closure_subset_iff.mpr (show Ico (0:ℝ) 1 ⊆ _ from fun y hy => F_integral hy.1 hy.2 x)
  rw [closure_Ico (zero_ne_one' ℝ)] at h
  exact h ⟨hr,hu⟩

theorem angle_monotone {r : ℝ} (hr : 0≤r) (hu : r≤1) : Monotone (F r) := by
  intro x y hxy
  rw [F_integral_closed hr hu x, F_integral_closed hr hu y]
  have hcont : Continuous (fun u => (rho r u)^2) := by unfold rho; fun_prop
  have h := intervalIntegral.integral_add_adjacent_intervals (μ:=MeasureTheory.volume) (hcont.intervalIntegrable 0 x) (hcont.intervalIntegrable x y)
  have hnon := intervalIntegral.integral_nonneg_of_forall (μ:=MeasureTheory.volume) hxy (fun u => sq_nonneg (rho r u))
  linarith

theorem angle_strict {r : ℝ} (hr : 0≤r) (hu : r<1) : StrictMono (F r) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(angle_deriv hr hu x).deriv]
  have := rho_pos hr hu x
  positivity

theorem half_le_F {r x : ℝ} (hr : 0≤r) (hu : r≤1) (hx : 0≤x) (hπ : x≤π) : x/2 ≤ F r x := by
  rcases hx.eq_or_lt with rfl | h
  · simp
  rcases hπ.eq_or_lt with rfl | h'
  · simp
  simpa only [F_zero_radius] using (radial_strict h h').monotoneOn (show 0 ∈ Icc (0:ℝ) 1 by simp) ⟨hr,hu⟩ hr

theorem F_one_left {x : ℝ} (hx : 0≤x) (hu : x≤π/2) : F 1 x = x+sin x*cos x := by
  have hc := Real.cos_nonneg_of_mem_Icc (show x ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [Real.pi_pos],hu⟩)
  have hs : 1-(sin x)^2 = (cos x)^2 := by linarith [Real.sin_sq_add_cos_sq x]
  simp [F,cap,hs,Real.sqrt_sq hc,Real.arcsin_sin (by linarith [Real.pi_pos]) hu]
  ring

theorem F_one_right {x : ℝ} (hx : π/2≤x) (hu : x≤π) : F 1 x = π/2 := by
  have hz : F 1 (π/2) = π/2 := by rw [F_one_left (by positivity) le_rfl]; simp
  exact le_antisymm ((angle_monotone zero_le_one le_rfl hu).trans_eq (F_pi 1))
    (hz ▸ angle_monotone zero_le_one le_rfl hx)

theorem F_one_quarter : F 1 (π/4) = π/4+1/2 := by
  rw [F_one_left (by positivity) (by linarith [Real.pi_pos]),Real.sin_pi_div_four,Real.cos_pi_div_four]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem twice_F_one_quarter : π/2 < 2*F 1 (π/4) := by rw [F_one_quarter]; linarith

end DiskCDF

noncomputable section

open Real Set MeasureTheory
open scoped ENNReal

namespace DiskWedge

def rayLength (r u : ℝ) := √(1-r^2*(sin u)^2) + r*cos u

private theorem aux_sq {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (u : ℝ) :
    (r*cos u)^2 ≤ 1-r^2*(sin u)^2 := by
  have ht : (r*cos u)^2 + r^2*(sin u)^2 = r^2 := by
    linear_combination r^2 * Real.cos_sq_add_sin_sq u
  nlinarith [mul_nonneg (sub_nonneg.mpr hr') (show 0 ≤ 1+r by positivity)]

private theorem rad_ge {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (u : ℝ) :
    |r*cos u| ≤ √(1-r^2*(sin u)^2) := by
  have h := aux_sq hr hr' u
  exact (sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _)).mp (by
    rw [sq_abs, sq_sqrt ((sq_nonneg _).trans h)]
    exact h)

theorem rayLength_nonneg {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (u : ℝ) :
    0 ≤ rayLength r u := by
  dsimp [rayLength]
  linarith [rad_ge hr hr' u, neg_le_abs (r*cos u)]

theorem ray_disk_iff {r ρ : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hρ : 0 ≤ ρ) (u : ℝ) :
    (ρ*cos u-r)^2 + (ρ*sin u)^2 ≤ 1 ↔ ρ ≤ rayLength r u := by
  let d := 1-r^2*(sin u)^2
  have hd : 0 ≤ d := (sq_nonneg _).trans (aux_sq hr hr' u)
  have heq : (ρ*cos u-r)^2 + (ρ*sin u)^2 - 1 = (ρ-r*cos u)^2-d := by
    dsimp [d]
    linear_combination (ρ^2-r^2)*Real.cos_sq_add_sin_sq u
  have ht : (ρ-r*cos u)^2 ≤ d ↔ |ρ-r*cos u| ≤ √d := by
    rw [← sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _), sq_abs, sq_sqrt hd]
  have hlow : -(√d) ≤ ρ-r*cos u := by
    have h := (le_abs_self (r*cos u)).trans (rad_ge hr hr' u)
    dsimp [d]
    linarith
  change _ ↔ ρ ≤ √d+r*cos u
  rw [show (ρ*cos u-r)^2+(ρ*sin u)^2 ≤ 1 ↔ (ρ-r*cos u)^2 ≤ d by constructor <;> intro h <;> linarith,
    ht, abs_le]
  constructor
  · rintro ⟨_,h⟩; linarith
  · intro h; exact ⟨hlow, by linarith⟩

private def polarDomain (r x : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ Ioo 0 x ∧ p.1 ∈ Ioc 0 (rayLength r p.2)}

private theorem continuous_ray (r : ℝ) : Continuous (rayLength r) := by
  unfold rayLength
  fun_prop

private theorem measurable_domain (r x : ℝ) : MeasurableSet (polarDomain r x) := by
  exact (measurable_snd measurableSet_Ioo).inter
    ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst ((continuous_ray r).measurable.comp measurable_snd)))

private theorem wedge_preimage {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (x : ℝ) :
    wedge r x = (fun z : ℝ × ℝ => (r,0)+z) ⁻¹' (polarCoord.symm '' polarDomain r x) := by
  ext z
  constructor
  · rintro ⟨hd,ρ,hρ,u,hu,rfl⟩
    exact ⟨(ρ,u),⟨hu,hρ,(ray_disk_iff hr hr' hρ.le u).mp hd⟩,
      by ext <;> simp [polarCoord_symm_apply]⟩
  · rintro ⟨⟨ρ,u⟩,⟨hu,hρ,hlen⟩,hz⟩
    have heq : z = (ρ*cos u-r,ρ*sin u) := by
      have hx := congrArg Prod.fst hz
      have hy := congrArg Prod.snd hz
      change ρ*cos u = r+z.1 at hx
      change ρ*sin u = 0+z.2 at hy
      exact Prod.ext (by dsimp; linarith) (by dsimp; linarith)
    subst z
    exact ⟨(ray_disk_iff hr hr' hρ.le u).mpr hlen,ρ,hρ,u,hu,rfl⟩

private theorem radial_lintegral (L : ℝ) (hL : 0 ≤ L) :
    (∫⁻ ρ in Ioc (0:ℝ) L, ENNReal.ofReal ρ) = ENNReal.ofReal (L^2/2) := by
  have hi : IntegrableOn (fun t : ℝ => t) (Ioc 0 L) :=
    (continuous_id.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 L)] (fun ρ : ℝ => ρ) :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun _ h => h.1.le)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn, ← intervalIntegral.integral_of_le hL,
    integral_id]
  norm_num

theorem wedge_area {r x : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ π) :
    volume.real (wedge r x) = (1/2) * ∫ u in (0:ℝ)..x, (rayLength r u)^2 := by
  classical
  let f := fun p : ℝ × ℝ => ENNReal.ofReal p.1
  let G := (polarDomain r x).indicator f
  have hsub : polarDomain r x ⊆ polarCoord.target := by
    rintro p ⟨hu,hρ⟩
    exact ⟨hρ.1, (neg_lt_zero.mpr pi_pos).trans hu.1, hu.2.trans_le hx'⟩
  have hj := lintegral_abs_det_fderiv_eq_addHaar_image (volume : Measure (ℝ×ℝ))
    (measurable_domain r x) (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
    (polarCoord.symm.injOn.mono hsub)
  have hmG : Measurable G :=
    (ENNReal.measurable_ofReal.comp measurable_fst).indicator (measurable_domain r x)
  have hsec (u : ℝ) : (∫⁻ ρ : ℝ, G (ρ,u)) =
      (Ioo 0 x).indicator (fun v => ENNReal.ofReal ((rayLength r v)^2/2)) u := by
    by_cases hu : u ∈ Ioo 0 x
    · rw [indicator_of_mem hu, ← radial_lintegral _ (rayLength_nonneg hr hr' u),
        ← lintegral_indicator measurableSet_Ioc]
      apply lintegral_congr
      intro ρ
      simp [G, f, Set.indicator, polarDomain, hu.1, hu.2]
    · rw [indicator_of_notMem hu]
      have hzero : ∀ ρ : ℝ, G (ρ,u) = 0 := by
        intro ρ
        exact indicator_of_notMem (fun hp : (ρ,u) ∈ polarDomain r x => hu hp.1) _
      simp [hzero]
  have h1 : volume (wedge r x) = ∫⁻ p : ℝ × ℝ, G p := by
    rw [wedge_preimage hr hr', measure_preimage_add, ← hj, lintegral_indicator (measurable_domain r x)]
    apply setLIntegral_congr_fun (measurable_domain r x)
    intro p hp
    change ENNReal.ofReal |(fderivPolarCoordSymm p).det| = ENNReal.ofReal p.1
    rw [det_fderivPolarCoordSymm, abs_of_pos hp.2.1]
  have hvol : volume (wedge r x) = ENNReal.ofReal (∫ u in (0:ℝ)..x, (rayLength r u)^2/2) := by
    rw [h1, Measure.volume_eq_prod, lintegral_prod_symm' G hmG, lintegral_congr hsec,
      lintegral_indicator measurableSet_Ioo, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      intervalIntegral.integral_of_le hx]
    symm
    apply ofReal_integral_eq_lintegral_ofReal _ (Filter.Eventually.of_forall (fun _ => by positivity))
    exact (((continuous_ray r).pow 2).div_const 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hpos : 0 ≤ ∫ u in (0:ℝ)..x, (rayLength r u)^2/2 :=
    intervalIntegral.integral_nonneg hx (fun _ _ => by positivity)
  rw [measureReal_def,hvol,ENNReal.toReal_ofReal hpos,intervalIntegral.integral_div]
  ring







theorem wedge_measurable {r x : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hx' : x ≤ π) :
    MeasurableSet (wedge r x) := by
  rw [wedge_preimage hr hr']
  apply MeasurableSet.preimage _ (measurable_const.add measurable_id)
  apply measurable_image_of_fderivWithin (measurable_domain r x)
      (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
  apply polarCoord.symm.injOn.mono
  rintro p ⟨hu,hρ⟩
  exact ⟨hρ.1, (neg_lt_zero.mpr pi_pos).trans hu.1, hu.2.trans_le hx'⟩

private theorem wedge_finite (r x : ℝ) : volume (wedge r x) ≠ ∞ := by
  apply ne_top_of_le_ne_top (b := volume (Icc ((-1,-1):ℝ×ℝ) (1,1))) isCompact_Icc.measure_lt_top.ne
  apply measure_mono
  intro z hz
  have hd := hz.1
  have h₁ : |z.1| ≤ 1 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).1
    (by rw [sq_abs]; nlinarith [sq_nonneg z.2])
  have h₂ : |z.2| ≤ 1 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).1
    (by rw [sq_abs]; nlinarith [sq_nonneg z.1])
  exact ⟨⟨(abs_le.mp h₁).1,(abs_le.mp h₂).1⟩,⟨(abs_le.mp h₁).2,(abs_le.mp h₂).2⟩⟩

private theorem above_axis {r x : ℝ} (hx : x ≤ π) {z : ℝ×ℝ} (hz : z∈wedge r x) :
    0 < z.2 := by
  obtain ⟨_,ρ,hρ,u,hu,rfl⟩ := hz
  exact mul_pos hρ (sin_pos_of_pos_of_lt_pi hu.1 (hu.2.trans_le hx))

private theorem reflect_preserves :
    MeasurePreserving (fun z : ℝ × ℝ => (z.1, -z.2)) volume volume := by
  exact (MeasurePreserving.id (μ := (volume : Measure ℝ))).prod (Measure.measurePreserving_neg volume)

theorem inwardWedge_area {r a b : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (ha : 0 ≤ a) (ha' : a ≤ π) (hb : 0 ≤ b) (hb' : b ≤ π) :
    volume.real (inwardWedge r a b) =
      (1/2)*(∫ u in (0:ℝ)..a, (rayLength r u)^2) +
      (1/2)*(∫ u in (0:ℝ)..b, (rayLength r u)^2) := by
  have hm := wedge_measurable hr hr' hb'
  have hmr : MeasurableSet (reflectedWedge r b) := hm.preimage reflect_preserves.measurable
  have hmvol : volume (reflectedWedge r b) = volume (wedge r b) :=
    reflect_preserves.measure_preimage hm.nullMeasurableSet
  have hdis : Disjoint (wedge r a) (reflectedWedge r b) := by
    refine Set.disjoint_left.mpr (fun z hz hzr => ?_)
    have h₁ := above_axis ha' hz
    have h₂ := above_axis hb' (show (z.1,-z.2) ∈ wedge r b from hzr)
    dsimp at h₂
    linarith
  have hzero : volume (centerRay r) = 0 := by
    apply measure_mono_null (t := (univ : Set ℝ) ×ˢ ({0} : Set ℝ))
    · exact fun _ hz => ⟨mem_univ _, hz.1⟩
    · simp [Measure.volume_eq_prod, Measure.prod_prod]
  have harea : volume (inwardWedge r a b) = volume (wedge r a ∪ reflectedWedge r b) := by
    apply le_antisymm
    · exact (measure_union_le _ _).trans (by rw [hzero,add_zero])
    · exact measure_mono subset_union_left
  rw [measureReal_def, harea, ← measureReal_def, measureReal_union hdis hmr (wedge_finite r a)
    (hmvol.trans_ne (wedge_finite r b)), wedge_area hr hr' ha ha',
    measureReal_def, hmvol, ← measureReal_def, wedge_area hr hr' hb hb']


end DiskWedge
end

namespace DiskOtherPieces

open Real Set MeasureTheory DiskWedge DiskCDF
open scoped ENNReal









theorem disk_volume : volume disk = (NNReal.pi : ℝ≥0∞) := by
  have h : disk = Complex.measurableEquivRealProd.symm ⁻¹' Metric.closedBall (0:ℂ) 1 := by
    ext p
    change p.1^2+p.2^2 ≤ 1 ↔ dist (Complex.equivRealProd.symm p) 0 ≤ 1
    rw [dist_zero_right, Complex.norm_def]
    change _ ↔ √(p.1*p.1 + p.2*p.2) ≤ 1
    rw [Real.sqrt_le_iff]
    constructor
    · intro h; exact ⟨by norm_num, by nlinarith⟩
    · rintro ⟨_,h⟩; nlinarith
  rw [h, Complex.volume_preserving_equiv_real_prod.symm.measure_preimage
    Metric.isClosed_closedBall.measurableSet.nullMeasurableSet]
  simp

theorem disk_area : volume.real disk = π := by simp [measureReal_def,disk_volume]

private theorem subset_disk (r a b : ℝ) : inwardWedge r a b ⊆ disk := by
  rintro p ((hp | hp) | hp)
  · exact hp.1
  · have h := (show (p.1,-p.2) ∈ wedge r b from hp).1
    simpa [disk] using h
  · rcases hp with ⟨hy,_,hx⟩
    simpa [disk,hy] using hx

private theorem refl_meas_pres :
    MeasurePreserving (fun z : ℝ × ℝ => (z.1, -z.2)) volume volume :=
  (MeasurePreserving.id (μ := (volume : Measure ℝ))).prod (Measure.measurePreserving_neg volume)

private theorem inward_meas {r x y : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) (hx : x ≤ π) (hy : y ≤ π) :
    MeasurableSet (inwardWedge r x y) := by
  apply MeasurableSet.union ((wedge_measurable hr hu hx).union
    ((wedge_measurable hr hu hy).preimage refl_meas_pres.measurable))
  exact (measurableSet_eq_fun measurable_snd measurable_const).inter
    ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le (measurable_fst.pow_const 2) measurable_const))

private theorem wedge_nested {r x y : ℝ} (h : x ≤ y) : wedge r x ⊆ wedge r y := by
  rintro p ⟨hd,ρ,hρ,u,hu,hp⟩
  exact ⟨hd,ρ,hρ,u,⟨hu.1,hu.2.trans_le h⟩,hp⟩

private theorem rho_eq (r u : ℝ) : rayLength r u = rho r u := by
  simp [rayLength,rho,mul_pow]

theorem upper_wedge_F {r x : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ π) :
    volume.real (wedge r x) = F r x := by
  rw [wedge_area hr hu hx hx', F_integral_closed hr hu]
  simp only [rho_eq]

theorem lower_wedge_F {r x : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ π) :
    volume.real (reflectedWedge r x) = F r x := by
  rw [measureReal_def, reflectedWedge,
    refl_meas_pres.measure_preimage (wedge_measurable hr hu hx').nullMeasurableSet,
    ← measureReal_def, upper_wedge_F hr hu hx hx']

theorem inward_area_F {r a b : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ π)
    (hb : 0 ≤ b) (hb' : b ≤ π) : volume.real (inwardWedge r a b) = F r a+F r b := by
  rw [inwardWedge_area hr hu ha ha' hb hb', F_integral_closed hr hu, F_integral_closed hr hu]
  simp only [rho_eq]

theorem other_areas {r a b : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ π) :
    volume.real (upperPiece r a b) = F r (π-b)-F r a ∧
    volume.real (lowerPiece r a b) = F r (π-a)-F r b ∧
    volume.real (oppositePiece r a b) = π-(F r (π-b)+F r (π-a)) := by
  have hfin : volume disk ≠ ∞ := by rw [disk_volume]; exact ENNReal.coe_ne_top
  have hfd (x : ℝ) : volume (wedge r x) ≠ ∞ :=
    measure_ne_top_of_subset (fun _ h => h.1) hfin
  have hfr (x : ℝ) : volume (reflectedWedge r x) ≠ ∞ := by
    apply measure_ne_top_of_subset _ hfin
    intro p hp
    have h := (show (p.1,-p.2) ∈ wedge r x from hp).1
    simpa [disk] using h
  have hab₁ := wedge_nested (r:=r) (show a ≤ π-b by linarith)
  have hab₂ : reflectedWedge r b ⊆ reflectedWedge r (π-a) :=
    Set.preimage_mono (wedge_nested (by linarith))
  constructor
  · rw [upperPiece, measureReal_sdiff hab₁ (wedge_measurable hr hu (by linarith)) (hfd _),
      upper_wedge_F hr hu (by linarith) (by linarith), upper_wedge_F hr hu ha (by linarith)]
  constructor
  · rw [lowerPiece, measureReal_sdiff hab₂ ((wedge_measurable hr hu (by linarith)).preimage
      refl_meas_pres.measurable) (hfr _), lower_wedge_F hr hu (by linarith) (by linarith),
      lower_wedge_F hr hu hb (by linarith)]
  · rw [oppositePiece, measureReal_sdiff (subset_disk ..)
      (inward_meas hr hu (by linarith) (by linarith)) hfin, disk_area,
      inward_area_F hr hu (by linarith) (by linarith) (by linarith) (by linarith)]

theorem pieces_cover (r a b : ℝ) :
    ((inwardWedge r a b ∪ upperPiece r a b) ∪ lowerPiece r a b) ∪ oppositePiece r a b = disk := by
  have hc := subset_disk r (π-b) (π-a)
  ext z
  constructor
  · rintro (((h | h) | h) | h)
    · exact subset_disk r a b h
    · exact hc (Or.inl (Or.inl h.1))
    · exact hc (Or.inl (Or.inr h.1))
    · exact h.1
  · intro hd
    by_cases hi : z ∈ inwardWedge r (π-b) (π-a)
    · rcases hi with ((h | h) | h)
      · by_cases ha : z ∈ wedge r a
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ha))))
        · exact Or.inl (Or.inl (Or.inr ⟨h,ha⟩))
      · by_cases hb : z ∈ reflectedWedge r b
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hb))))
        · exact Or.inl (Or.inr ⟨h,hb⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inr ⟨hd,hi⟩

private theorem upper_positive {r t : ℝ} (ht : t ≤ π) {z : ℝ×ℝ} (hz : z∈wedge r t) :
    0 < z.2 := by
  obtain ⟨_,ρ,hρ,u,hu,rfl⟩ := hz
  exact mul_pos hρ (sin_pos_of_pos_of_lt_pi hu.1 (hu.2.trans_le ht))

private theorem lower_negative {r t : ℝ} (ht : t ≤ π) {z : ℝ×ℝ} (hz : z∈reflectedWedge r t) :
    z.2 < 0 := neg_pos.mp (upper_positive ht (show (z.1,-z.2)∈wedge r t from hz))

theorem pieces_disjoint {r a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ π) :
    let W := inwardWedge r a b
    let U := upperPiece r a b
    let L := lowerPiece r a b
    let O := oppositePiece r a b
    Disjoint W U ∧ Disjoint W L ∧ Disjoint W O ∧ Disjoint U L ∧ Disjoint U O ∧ Disjoint L O := by
  have hU {z : ℝ×ℝ} (hz : z∈wedge r (π-b)) : 0 < z.2 := upper_positive (by linarith) hz
  have hL {z : ℝ×ℝ} (hz : z∈reflectedWedge r (π-a)) : z.2 < 0 := lower_negative (by linarith) hz
  have hA {z : ℝ×ℝ} (hz : z∈wedge r a) : 0 < z.2 := upper_positive (by linarith) hz
  have hB {z : ℝ×ℝ} (hz : z∈reflectedWedge r b) : z.2 < 0 := lower_negative (by linarith) hz
  have h₁ := wedge_nested (r:=r) (show a≤π-b by linarith)
  have h₂ : reflectedWedge r b ⊆ reflectedWedge r (π-a) :=
    preimage_mono (wedge_nested (by linarith))
  refine ⟨Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_,
    Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_⟩
  · rintro z ((hz|hz)|hz) h
    · exact h.2 hz
    · exact (hB hz).asymm (hU h.1)
    · exact (hU h.1).ne' hz.1
  · rintro z ((hz|hz)|hz) h
    · exact (hA hz).asymm (hL h.1)
    · exact h.2 hz
    · exact (hL h.1).ne hz.1
  · rintro z ((hz|hz)|hz) h
    · exact h.2 (Or.inl (Or.inl (h₁ hz)))
    · exact h.2 (Or.inl (Or.inr (h₂ hz)))
    · exact h.2 (Or.inr hz)
  · exact fun _ h₃ h₄ => (hU h₃.1).asymm (hL h₄.1)
  · exact fun _ h₃ h₄ => h₄.2 (Or.inl (Or.inl h₃.1))
  · exact fun _ h₃ h₄ => h₄.2 (Or.inl (Or.inr h₃.1))

theorem areas_sum {r a b : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ π) :
    volume.real (inwardWedge r a b) + volume.real (upperPiece r a b) +
    volume.real (lowerPiece r a b) + volume.real (oppositePiece r a b) = π := by
  obtain ⟨h₁,h₂,h₃⟩ := other_areas hr hu ha hb hab
  rw [inward_area_F hr hu ha (by linarith) hb (by linarith),h₁,h₂,h₃]
  ring

theorem other_bounds {r a b : ℝ} (hr : 0 ≤ r) (hu : r < 1) (ha : 0 < a) (hb : 0 < b)
    (hab : a+b < π) :
    volume.real (upperPiece r a b) ∈ Ioo 0 (π/2) ∧
    volume.real (lowerPiece r a b) ∈ Ioo 0 (π/2) ∧
    volume.real (oppositePiece r a b) ∈ Ioo 0 (π/2) := by
  obtain ⟨h₁,h₂,h₃⟩ := other_areas hr hu.le ha.le hb.le hab.le
  rw [h₁,h₂,h₃]
  have hs := angle_strict hr hu
  have ha0 := hs ha
  have hb0 := hs hb
  have haπ := hs (show π-a < π by linarith)
  have hbπ := hs (show π-b < π by linarith)
  simp only [F_zero,F_pi] at ha0 hb0 haπ hbπ
  have hl₁ := half_le_F hr hu.le (show 0≤π-a by linarith) (show π-a≤π by linarith)
  have hl₂ := half_le_F hr hu.le (show 0≤π-b by linarith) (show π-b≤π by linarith)
  exact ⟨⟨sub_pos.mpr (hs (by linarith)),by linarith⟩,
    ⟨sub_pos.mpr (hs (by linarith)),by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem allSmall_iff {r a b : ℝ} (hr : 0 ≤ r) (hu : r < 1) (ha : 0 < a) (hb : 0 < b)
    (hab : a+b < π) :
    (volume.real (inwardWedge r a b) < π/2 ∧ volume.real (upperPiece r a b) < π/2 ∧
      volume.real (lowerPiece r a b) < π/2 ∧ volume.real (oppositePiece r a b) < π/2) ↔
    F r a+F r b < π/2 := by
  obtain ⟨h₁,h₂,h₃⟩ := other_bounds hr hu ha hb hab
  rw [inward_area_F hr hu.le ha.le (by linarith) hb.le (by linarith)]
  exact ⟨And.left, fun h => ⟨h,h₁.2,h₂.2,h₃.2⟩⟩

def faceInequalities (A B C D : ℝ) : Prop :=
  A < B+C+D ∧ B < A+C+D ∧ C < A+B+D ∧ D < A+B+C

theorem faceInequalities_iff {r a b : ℝ} (hr : 0 ≤ r) (hu : r < 1)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b < π) :
    faceInequalities (volume.real (inwardWedge r a b)) (volume.real (upperPiece r a b))
      (volume.real (lowerPiece r a b)) (volume.real (oppositePiece r a b)) ↔ F r a+F r b < π/2 := by
  rw [← allSmall_iff hr hu ha hb hab]
  have h := areas_sum hr hu.le ha.le hb.le hab.le
  unfold faceInequalities
  constructor <;> rintro ⟨h₁,h₂,h₃,h₄⟩ <;> exact ⟨by linarith,by linarith,by linarith,by linarith⟩



end DiskOtherPieces

open Matrix
namespace TetraAreas





private theorem len_two (u : Point) : length ((2:ℝ) • u) = 2 * length u := by
  simp only [length, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [show (2:ℝ) * (2 * (u ⬝ᵥ u)) = 2^2 * (u ⬝ᵥ u) by ring,
    Real.sqrt_mul (sq_nonneg (2:ℝ)), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]

private theorem dual (a b c : Point) :
    (c ⨯₃ a) ⨯₃ (a ⨯₃ b) = (a ⬝ᵥ (b ⨯₃ c)) • a := by
  ext i
  fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

private theorem last_normal (u v w : Point) :
    (v-u) ⨯₃ (w-u) = v ⨯₃ w + w ⨯₃ u + u ⨯₃ v := by
  ext i
  fin_cases i <;> simp [cross_apply] <;> ring

private theorem inv_pair (a b c : Point) (k : ℝ) (hk : k^2*(a ⬝ᵥ (b ⨯₃ c)) = 2) :
    (k • (c ⨯₃ a)) ⨯₃ (k • (a ⨯₃ b)) = (2:ℝ) • a := by
  calc
    _ = k • (k • ((c ⨯₃ a) ⨯₃ (a ⨯₃ b))) := by
      ext i; fin_cases i <;> simp [cross_apply] <;> ring
    _ = _ := by
      rw [dual, smul_smul, smul_smul]
      congr 1
      nlinarith only [hk]

theorem realizes_of_normals (a b c : Point) (ht : 0 < a ⬝ᵥ (b ⨯₃ c)) :
    Realizes (length a) (length b) (length c) (length (a+b+c)) := by
  let k := Real.sqrt (2/(a ⬝ᵥ (b ⨯₃ c)))
  have hq : 0 < 2/(a ⬝ᵥ (b ⨯₃ c)) := div_pos (by norm_num) ht
  have hk : k^2*(a ⬝ᵥ (b ⨯₃ c)) = 2 := by
    rw [show k^2 = 2/(a ⬝ᵥ (b ⨯₃ c)) from Real.sq_sqrt hq.le]
    exact div_mul_cancel₀ _ ht.ne'
  let u := k • (b ⨯₃ c)
  let v := k • (c ⨯₃ a)
  let w := k • (a ⨯₃ b)
  have ha : v ⨯₃ w = (2:ℝ) • a := inv_pair a b c k hk
  have hb : w ⨯₃ u = (2:ℝ) • b :=
    inv_pair b c a k (by rwa [← triple_product_permutation a b c])
  have hc : u ⨯₃ v = (2:ℝ) • c :=
    inv_pair c a b k (by rwa [triple_product_permutation c a b])
  refine ⟨u,v,w, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ha]
    change (k • (b ⨯₃ c)) ⬝ᵥ ((2:ℝ) • a) ≠ 0
    rw [smul_dotProduct, dotProduct_smul, dotProduct_comm _ a]
    change k * (2 * (a ⬝ᵥ (b ⨯₃ c))) ≠ 0
    have : 0 < k := Real.sqrt_pos.2 hq
    positivity
  · simp [faceArea,ha,len_two]
  · simp [faceArea,hb,len_two]
  · simp [faceArea,hc,len_two]
  · rw [faceArea,last_normal,ha,hb,hc,← smul_add,← smul_add,len_two]
    ring

private theorem joint (a b h : ℝ) (hh : 0<h) (h₁ : |a-b|<h) (h₂ : h<a+b) :
    ∃ x y : ℝ, 0<y ∧ x^2+y^2=a^2 ∧ (h-x)^2+y^2=b^2 := by
  let x := (a^2-b^2+h^2)/(2*h)
  have hx : 2*h*x=a^2-b^2+h^2 := by dsimp [x]; field_simp
  have h₃ := abs_lt.mp h₁
  have hprod : 0 < (a+b+h)*(a+b-h)*(h+a-b)*(h+b-a) := by
    apply mul_pos _ (by linarith)
    apply mul_pos _ (by linarith)
    exact mul_pos (by linarith) (by linarith)
  have hfac : 4*h^2*(a^2-x^2)=(a+b+h)*(a+b-h)*(h+a-b)*(h+b-a) := by
    calc
      _ = 4*h^2*a^2 - (2*h*x)^2 := by ring
      _ = _ := by rw [hx]; ring
  have hpos : 0 < a^2-x^2 := by
    rw [← hfac] at hprod
    exact pos_of_mul_pos_right hprod (by positivity)
  refine ⟨x,Real.sqrt (a^2-x^2),Real.sqrt_pos.2 hpos,?_,?_⟩ <;>
    rw [Real.sq_sqrt hpos.le] <;> nlinarith only [hx]

theorem realizes_of_strict {a b c d : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (h₁ : a<b+c+d) (h₂ : b<a+c+d) (h₃ : c<a+b+d) (h₄ : d<a+b+c) :
    Realizes a b c d := by
  have hl : max |a-b| |c-d| < min (a+b) (c+d) := by
    apply max_lt <;> apply lt_min <;> apply abs_lt.mpr <;> constructor <;> linarith
  obtain ⟨s,hs,ht⟩ := exists_between hl
  have hs₁ := (max_lt_iff.mp hs).1
  have hs₂ := (max_lt_iff.mp hs).2
  have ht₁ := (lt_min_iff.mp ht).1
  have ht₂ := (lt_min_iff.mp ht).2
  have hspos := lt_of_le_of_lt (abs_nonneg (a-b)) hs₁
  obtain ⟨x,y,hy,ha',hb'⟩ := joint a b s hspos hs₁ ht₁
  obtain ⟨z,w,hw,hc',hd'⟩ := joint c d s hspos hs₂ ht₂
  let u : Point := ![x,y,0]
  let v : Point := ![s-x,-y,0]
  let t : Point := ![-z,0,-w]
  have htr : 0 < u ⬝ᵥ (v ⨯₃ t) := by
    have e : u ⬝ᵥ (v ⨯₃ t) = s*y*w := by simp [u,v,t,cross_apply]; ring
    rw [e]; positivity
  have ea : length u = a := by
    rw [length,show u ⬝ᵥ u=a^2 by simp [u]; nlinarith only [ha'], Real.sqrt_sq ha.le]
  have eb : length v = b := by
    rw [length,show v ⬝ᵥ v=b^2 by simp [v]; nlinarith only [hb'], Real.sqrt_sq hb.le]
  have ec : length t = c := by
    rw [length,show t ⬝ᵥ t=c^2 by simp [t]; nlinarith only [hc'], Real.sqrt_sq hc.le]
  have ed : length (u+v+t) = d := by
    rw [length,show (u+v+t) ⬝ᵥ (u+v+t)=d^2 by
      simp [u,v,t]; nlinarith only [hd'], Real.sqrt_sq hd.le]
  simpa only [ea,eb,ec,ed] using realizes_of_normals u v t htr

private theorem normsq (u : Point) : (length u)^2 = u ⬝ᵥ u :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg (u i))

private theorem len_pos {u : Point} (hu : u ≠ 0) : 0 < length u := by
  apply Real.sqrt_pos.mpr
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (u i))
    (Ne.symm (dotProduct_self_eq_zero.not.mpr hu))

private theorem len_neg (u : Point) : length (-u) = length u := by
  simp [length,neg_dotProduct,dotProduct_neg]

private theorem triangle (u v : Point) : length (u+v) ≤ length u + length v ∧
    (u ⨯₃ v ≠ 0 → length (u+v) < length u + length v) := by
  have hu : 0 ≤ length u := Real.sqrt_nonneg _
  have hv : 0 ≤ length v := Real.sqrt_nonneg _
  have hc : (length u * length v)^2 = (u ⬝ᵥ v)^2 + (length (u ⨯₃ v))^2 := by
    rw [mul_pow,normsq,normsq,normsq,cross_dot_cross,dotProduct_comm v u]
    ring
  have hs : (length (u+v))^2 = (length u)^2 + (length v)^2 + 2 * (u ⬝ᵥ v) := by
    rw [normsq,normsq,normsq,add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm v u]
    ring
  constructor
  · have hinner : u ⬝ᵥ v ≤ length u * length v :=
      le_of_sq_le_sq (by linarith only [hc,sq_nonneg (length (u ⨯₃ v))]) (mul_nonneg hu hv)
    apply le_of_sq_le_sq _ (add_nonneg hu hv)
    nlinarith only [hs,hinner]
  · intro hn
    have hinner : u ⬝ᵥ v < length u * length v :=
      (abs_lt_of_sq_lt_sq' (by linarith only [hc,sq_pos_of_pos (len_pos hn)]) (mul_nonneg hu hv)).2
    have hp : 0 ≤ length (u+v) := Real.sqrt_nonneg _
    apply (sq_lt_sq₀ hp (add_nonneg hu hv)).mp
    nlinarith only [hs,hinner]

private theorem omit_one (a b c s : Point) (hs : s=a+(b+c)) (hbc : b ⨯₃ c ≠ 0) :
    length a < length b + length c + length s := by
  have he : s + -(b+c) = a := by rw [hs]; abel
  have hb := (triangle b c).2 hbc
  have hh := (triangle s (-(b+c))).1
  rw [he,len_neg] at hh
  linarith

theorem strict_of_realizes {a b c d : ℝ} (h : Realizes a b c d) :
    0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ a<b+c+d ∧ b<a+c+d ∧ c<a+b+d ∧ d<a+b+c := by
  obtain ⟨u,v,w,ht,ha,hb,hc,hd⟩ := h
  let A := v ⨯₃ w
  let B := w ⨯₃ u
  let C := u ⨯₃ v
  let D := A+B+C
  have hvw : v ⬝ᵥ (w ⨯₃ u) ≠ 0 := by rwa [← triple_product_permutation u v w]
  have hwu : w ⬝ᵥ (u ⨯₃ v) ≠ 0 := by rwa [triple_product_permutation w u v]
  have hu : u ≠ 0 := by intro h; simp [h] at ht
  have hv : v ≠ 0 := by intro h; simp [h] at hvw
  have hw : w ≠ 0 := by intro h; simp [h] at hwu
  have hA : A ≠ 0 := by intro h; exact ht (by change u ⬝ᵥ A = 0; simp [h])
  have hB : B ≠ 0 := by intro h; exact hvw (by change v ⬝ᵥ B = 0; simp [h])
  have hC : C ≠ 0 := by intro h; exact hwu (by change w ⬝ᵥ C = 0; simp [h])
  have hD : D ≠ 0 := by
    have hsum : u ⬝ᵥ D = u ⬝ᵥ (v ⨯₃ w) := by simp [D,A,B,C,dotProduct_add]
    intro he
    rw [he,dotProduct_zero] at hsum
    exact ht hsum.symm
  have hBC : B ⨯₃ C ≠ 0 := by
    show (w ⨯₃ u) ⨯₃ (u ⨯₃ v) ≠ 0
    rw [dual]; exact smul_ne_zero ht hu
  have hCA : C ⨯₃ A ≠ 0 := by
    show (u ⨯₃ v) ⨯₃ (v ⨯₃ w) ≠ 0
    rw [dual]; exact smul_ne_zero hvw hv
  have hAB : A ⨯₃ B ≠ 0 := by
    show (v ⨯₃ w) ⨯₃ (w ⨯₃ u) ≠ 0
    rw [dual]; exact smul_ne_zero hwu hw
  have h₁ := omit_one A B C D (by dsimp [D]; abel) hBC
  have h₂ := omit_one B C A D (by dsimp [D]; abel) hCA
  have h₃ := omit_one C A B D (by dsimp [D]; abel) hAB
  have h₄ : length D < length A + length B + length C := by
    change length ((A+B)+C) < _
    linarith only [(triangle (A+B) C).1, (triangle A B).2 hAB]
  simp only [faceArea,sub_zero] at ha hb hc
  rw [faceArea,last_normal] at hd
  change length A / 2 = a at ha
  change length B / 2 = b at hb
  change length C / 2 = c at hc
  change length D / 2 = d at hd
  have pA := len_pos hA
  have pB := len_pos hB
  have pC := len_pos hC
  have pD := len_pos hD
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem realizes_iff {a b c d : ℝ} :
    Realizes a b c d ↔
    0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ a<b+c+d ∧ b<a+c+d ∧ c<a+b+d ∧ d<a+b+c :=
  ⟨strict_of_realizes, fun ⟨ha,hb,hc,hd,h₁,h₂,h₃,h₄⟩ =>
    realizes_of_strict ha hb hc hd h₁ h₂ h₃ h₄⟩

theorem realizes_iff_lt_half {a b c d total : ℝ} (ha : 0<a) (hb : 0<b)
    (hc : 0<c) (hd : 0<d) (hs : a+b+c+d=total) :
    Realizes a b c d ↔ a<total/2 ∧ b<total/2 ∧ c<total/2 ∧ d<total/2 := by
  rw [realizes_iff]
  constructor
  · rintro ⟨_,_,_,_,h₁,h₂,h₃,h₄⟩
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨ha,hb,hc,hd,by linarith,by linarith,by linarith,by linarith⟩

end TetraAreas

namespace DiskRadialLaw
open MeasureTheory Set Real
open scoped ENNReal





theorem radius_cont : Continuous radius := by unfold radius; fun_prop

theorem disk_measurable (r : ℝ) : MeasurableSet (disk r) := radius_cont.measurable measurableSet_Iic

private theorem radius_equiv (z : ℂ) : radius (Complex.measurableEquivRealProd z) = ‖z‖ :=
  (Complex.norm_eq_sqrt_sq_add_sq z).symm

theorem disk_volume (r : ℝ) : volume (disk r) = (ENNReal.ofReal r)^2 * ENNReal.ofReal π := by
  have he : Complex.measurableEquivRealProd ⁻¹' disk r = Metric.closedBall 0 r := by
    ext z
    change radius (Complex.measurableEquivRealProd z) ≤ r ↔ dist z 0 ≤ r
    rw [radius_equiv,dist_zero_right]
  rw [← Complex.volume_preserving_equiv_real_prod.measure_preimage (disk_measurable r).nullMeasurableSet,
    he,Complex.volume_closedBall]
  simp only [← NNReal.coe_real_pi,ENNReal.ofReal_coe_nnreal]



instance : IsProbabilityMeasure areaLaw := by
  constructor
  rw [areaLaw,Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,disk_volume]
  simp only [smul_eq_mul,ENNReal.ofReal_one,one_pow,one_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr Real.pi_pos) ENNReal.ofReal_ne_top

theorem radius_cdf (x : ℝ) : (Measure.map radius areaLaw) (Iic x) = (ENNReal.ofReal (min x 1))^2 := by
  have h : (radius ⁻¹' Iic x) ∩ disk 1 = disk (min x 1) := by
    ext z
    change (radius z ≤ x ∧ radius z ≤ 1) ↔ radius z ≤ min x 1
    exact le_min_iff.symm
  rw [Measure.map_apply radius_cont.measurable measurableSet_Iic,areaLaw,Measure.smul_apply,
    Measure.restrict_apply (radius_cont.measurable measurableSet_Iic),h,disk_volume]
  rw [smul_eq_mul,mul_comm (ENNReal.ofReal π)⁻¹,mul_assoc,ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.mpr Real.pi_pos) ENNReal.ofReal_ne_top,mul_one]

theorem sqrt_cdf (x : ℝ) :
    (Measure.map Real.sqrt (volume.restrict (Ioo (0:ℝ) 1))) (Iic x) = (ENNReal.ofReal (min x 1))^2 := by
  rw [Measure.map_apply Real.continuous_sqrt.measurable measurableSet_Iic,
    Measure.restrict_apply (Real.continuous_sqrt.measurable measurableSet_Iic)]
  rcases lt_or_ge x 0 with h | hx
  · have he : (Real.sqrt ⁻¹' Iic x) ∩ Ioo 0 1 = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro u hu
      exact (not_le.mpr h) ((Real.sqrt_nonneg _).trans hu.1)
    rw [he,min_eq_left (by linarith),ENNReal.ofReal_of_nonpos h.le]
    simp
  rcases lt_or_ge x 1 with h | h
  · have hsq : x^2 < 1 := by nlinarith [mul_pos (show 0<1-x by linarith) (show 0<1+x by linarith)]
    have he : (Real.sqrt ⁻¹' Iic x) ∩ Ioo 0 1 = Ioc 0 (x^2) := by
      ext u
      change (Real.sqrt u ≤ x ∧ 0<u ∧ u<1) ↔ 0<u ∧ u≤x^2
      rw [Real.sqrt_le_iff]
      constructor
      · rintro ⟨⟨_,hux⟩,hu,_⟩; exact ⟨hu,hux⟩
      · rintro ⟨hu,hux⟩; exact ⟨⟨hx,hux⟩,hu,hux.trans_lt hsq⟩
    rw [he,Real.volume_Ioc,sub_zero,min_eq_left h.le,ENNReal.ofReal_pow hx]
  · have he : (Real.sqrt ⁻¹' Iic x) ∩ Ioo 0 1 = Ioo 0 1 := by
      refine inter_eq_right.mpr ?_
      intro u hu
      exact (Real.sqrt_le_iff.mpr ⟨hx,show u ≤ x^2 by nlinarith [hu.2,(sq_nonneg (x-1))]⟩)
    rw [he,Real.volume_Ioo,sub_zero,min_eq_right h]
    simp

theorem radius_law :
    Measure.map radius areaLaw = Measure.map Real.sqrt (volume.restrict (Ioo (0:ℝ) 1)) :=
  Measure.ext_of_Iic _ _ (fun x => (radius_cdf x).trans (sqrt_cdf x).symm)

theorem rotate_radius (u : Circle) (z : ℝ×ℝ) : radius (rotate u z) = radius z := by
  rw [rotate,radius_equiv,LinearIsometryEquiv.norm_map,← radius_equiv,MeasurableEquiv.apply_symm_apply]

theorem rotate_areaLaw (u : Circle) : MeasurePreserving (rotate u) areaLaw areaLaw := by
  have hvol : MeasurePreserving (rotate u) volume volume :=
    Complex.volume_preserving_equiv_real_prod.comp ((_root_.rotation u).measurePreserving.comp
      (Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd))
  refine ⟨hvol.measurable,?_⟩
  ext s hs
  have he : (rotate u ⁻¹' s) ∩ disk 1 = rotate u ⁻¹' (s ∩ disk 1) := by
    ext z
    change (rotate u z ∈ s ∧ radius z ≤ 1) ↔ (rotate u z ∈ s ∧ radius (rotate u z) ≤ 1)
    rw [rotate_radius]
  rw [Measure.map_apply hvol.measurable hs,areaLaw,Measure.smul_apply,Measure.smul_apply,
    Measure.restrict_apply (hvol.measurable hs),Measure.restrict_apply hs,he,
    hvol.measure_preimage (hs.inter (disk_measurable 1)).nullMeasurableSet]

theorem angle_quotient : MeasurePreserving (fun u : ℝ => (u : UnitAddCircle))
    (volume.restrict (Ioo (0:ℝ) 1)) volume := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  simpa using UnitAddCircle.measurePreserving_mk 0

theorem shift_angles {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {shift : X → UnitAddCircle} (hm : Measurable shift) :
    MeasurePreserving (fun z : X × UnitAddCircle × UnitAddCircle =>
      (z.1,shift z.1+z.2.1,shift z.1+z.2.2))
      (μ.prod (volume.prod volume)) (μ.prod (volume.prod volume)) := by
  apply (MeasurePreserving.id μ).skew_product
    (g := fun x (p : UnitAddCircle × UnitAddCircle) => (shift x + p.1, shift x + p.2))
  · unfold Function.uncurry
    fun_prop
  · exact Filter.Eventually.of_forall fun x => ((measurePreserving_add_left volume (shift x)).prod
      (measurePreserving_add_left volume (shift x))).map_eq

theorem joint_radius_angles {shift : ℝ×ℝ → UnitAddCircle} (hm : Measurable shift) :
    let U := (volume : Measure ℝ).restrict (Ioo 0 1)
    MeasurePreserving (fun z : (ℝ×ℝ) × ℝ × ℝ =>
      (radius z.1,shift z.1+(z.2.1 : UnitAddCircle),shift z.1+(z.2.2 : UnitAddCircle)))
      (areaLaw.prod (U.prod U)) ((Measure.map Real.sqrt U).prod (volume.prod volume)) := by
  let U := (volume : Measure ℝ).restrict (Ioo 0 1)
  let _ : IsFiniteMeasure U := isFiniteMeasure_restrict.mpr (by simp)
  have hq := (MeasurePreserving.id areaLaw).prod (angle_quotient.prod angle_quotient)
  have hr : MeasurePreserving radius areaLaw (Measure.map Real.sqrt U) := ⟨radius_cont.measurable,radius_law⟩
  exact (hr.prod (MeasurePreserving.id (volume.prod volume))).comp ((shift_angles areaLaw hm).comp hq)

end DiskRadialLaw

namespace DiskModel
open DiskCDF Real Set MeasureTheory



noncomputable def area (f : ℝ → ℝ) (z : Sample) : ℝ :=
  F (f z.1) (π*(1-max z.2.1 z.2.2)) + F (f z.1) (π*min z.2.1 z.2.2)

def event (f : ℝ → ℝ) : Set Sample := cube ∩ {z | area f z < π/2}

noncomputable def probability (f : ℝ → ℝ) : ℝ := volume.real (event f)

end DiskModel

namespace DiskModel
open DiskCDF Real Set MeasureTheory

theorem cube_open : IsOpen cube := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
theorem cube_volume : volume cube = 1 := by
  simp [cube,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo]

theorem area_cont {f : ℝ → ℝ} (hf : Continuous f) : Continuous (area f) := by
  unfold area F cap
  fun_prop

theorem event_open {f : ℝ → ℝ} (hf : Continuous f) : IsOpen (event f) :=
  cube_open.inter (isOpen_lt (area_cont hf) continuous_const)

theorem finite_sub {s : Set Sample} (hs : s ⊆ cube) : volume s ≠ ⊤ :=
  measure_ne_top_of_subset hs (by rw [cube_volume]; simp)

private theorem radii {u : ℝ} (hu : u∈Ioo (0:ℝ) 1) :
    sqrt u ∈ Icc (0:ℝ) 1 ∧ u ≤ sqrt u := by
  have hs := Real.sq_sqrt hu.1.le
  have hp := Real.sqrt_pos.mpr hu.1
  have ht := mul_pos hu.1 (sub_pos.mpr hu.2)
  constructor
  · exact ⟨hp.le, (Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith [hu.2]⟩)⟩
  · exact (Real.le_sqrt hu.1.le hu.1.le).mpr (by nlinarith)

theorem event_subset : event Real.sqrt ⊆ event id := by
  rintro z ⟨hc,hg⟩
  have hc' := hc
  obtain ⟨hu,hs,ht⟩ : z.1 ∈ Ioo 0 1 ∧ z.2.1 ∈ Ioo 0 1 ∧ z.2.2 ∈ Ioo 0 1 := hc'
  have hM := max_lt hs.2 ht.2
  have hm := lt_min hs.1 ht.1
  have h1 : 0 < π*(1-max z.2.1 z.2.2) := mul_pos pi_pos (by linarith)
  have h2 : π*(1-max z.2.1 z.2.2) < π := by
    exact mul_lt_of_lt_one_right pi_pos (by linarith [le_max_left z.2.1 z.2.2, hs.1])
  have h3 : 0<π*min z.2.1 z.2.2 := mul_pos pi_pos hm
  have h4 : π*min z.2.1 z.2.2 < π := mul_lt_of_lt_one_right pi_pos ((min_le_left ..).trans_lt hs.2)
  have H := radii hu
  have hh (x : ℝ) (hx : 0<x) (hx' : x<π) :=
    (radial_strict hx hx').monotoneOn ⟨hu.1.le,hu.2.le⟩ H.1 H.2
  exact ⟨hc,(add_le_add (hh _ h1 h2) (hh _ h3 h4)).trans_lt hg⟩

private theorem separating_sample : ∃ z ∈ cube, area id z < π/2 ∧ π/2 < area sqrt z := by
  let f := fun r : ℝ => 2*F r (π/4)
  have hf : Continuous f := continuous_const.mul (F_cont.comp (continuous_id.prodMk (continuous_const (y:=π/4))))
  have h0 : f 0 < π/2 := by simp [f]; linarith [pi_pos]
  have h1 : π/2 < f 1 := twice_F_one_quarter
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc (zero_le_one : (0:ℝ)≤1) hf.continuousOn ⟨h0.le,h1.le⟩
  have hr0 : 0<r := lt_of_le_of_ne hr.1 (by intro h; subst r; linarith)
  have hr1 : r<1 := lt_of_le_of_ne hr.2 (by intro h; subst r; linarith)
  let u := (r^2+r)/2
  have hgap : r^2<r := by nlinarith [mul_pos hr0 (sub_pos.mpr hr1)]
  have hur : u<r := by dsimp [u]; linarith
  have hup : 0<u := by dsimp [u]; positivity
  have hrt : r<sqrt u := (Real.lt_sqrt hr0.le).mpr (by dsimp [u]; linarith)
  let z : Sample := (u,1/4,3/4)
  have hz : z∈cube := ⟨⟨hup,hur.trans hr1⟩,by norm_num [z],by norm_num [z]⟩
  have H := radial_strict (x:=π/4) (by positivity) (by linarith [pi_pos])
  have hL := H ⟨hup.le,(hur.trans hr1).le⟩ hr hur
  have hH := H hr (radii ⟨hup,hur.trans hr1⟩).1 hrt
  have hz' (g : ℝ → ℝ) : area g z = 2*F (g u) (π/4) := by
    norm_num [area,z,max_def,min_def]
    rw [show π*(1/4)=π/4 by ring]
    ring
  refine ⟨z,hz,?_⟩
  rw [hz',hz']
  dsimp only [f] at he
  dsimp only [id_eq]
  constructor <;> linarith

theorem strict_probability : probability sqrt < probability id := by
  let T : Set Sample := event id ∩ {z | π/2 < area sqrt z}
  have hop : IsOpen T := (event_open continuous_id).inter (isOpen_lt continuous_const (area_cont continuous_sqrt))
  obtain ⟨z,hc,hL,hU⟩ := separating_sample
  have hne : T.Nonempty := ⟨z,⟨hc,hL⟩,hU⟩
  have hsub : T ⊆ cube := fun _ hz => hz.1.1
  have ht : 0 < volume.real T := ENNReal.toReal_pos (hop.measure_pos _ hne).ne' (finite_sub hsub)
  have d : Disjoint (event sqrt) T := disjoint_left.mpr fun z hx hy => (lt_asymm (show area sqrt z < π/2 from hx.2) (show π/2 < area sqrt z from hy.2))
  have hs : event sqrt ∪ T ⊆ event id := union_subset event_subset (fun _ h => h.1)
  have hu := measureReal_mono (μ:=volume) hs (finite_sub (fun _ h => h.1))
  rw [measureReal_union d hop.measurableSet (finite_sub (fun _ h => h.1)) (finite_sub hsub)] at hu
  unfold probability
  linarith

end DiskModel

namespace DiskDistribution
open DiskCDF DiskModel Real Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal

def squareEvent (f : ℝ → ℝ) : Set Sample :=
  cube ∩ {z | F (f z.1) (π*z.2.1) + F (f z.1) (π*z.2.2) < π/2}

private theorem test_measurable {f : ℝ → ℝ} (hf : Measurable f) :
    MeasurableSet {z : Sample | F (f z.1) (π*z.2.1) + F (f z.1) (π*z.2.2) < π/2} := by
  have h (g : Sample → ℝ) (hg : Measurable g) : Measurable (fun z => F (f z.1) (π*g z)) :=
    F_cont.measurable.comp ((hf.comp measurable_fst).prodMk (measurable_const.mul hg))
  exact measurableSet_lt ((h _ (measurable_fst.comp measurable_snd)).add (h _ (measurable_snd.comp measurable_snd))) measurable_const

theorem squareEvent_measurable {f : ℝ → ℝ} (hf : Measurable f) : MeasurableSet (squareEvent f) :=
  (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)).inter (test_measurable hf)

private def reflect : Sample → Sample := Prod.map id (Prod.map id (fun t : ℝ => 1-t))
private def swap : Sample → Sample := Prod.map id Prod.swap

private theorem preserving_reflect : MeasurePreserving reflect volume volume :=
  (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod (measurePreserving_sub_left volume (1:ℝ)))

private theorem preserving_swap : MeasurePreserving swap volume volume :=
  (MeasurePreserving.id _).prod measurePreserving_swap

private theorem refl_cube (z : Sample) : reflect z ∈ cube ↔ z ∈ cube := by
  change (_ ∧ _ ∧ 0<1-z.2.2 ∧ 1-z.2.2<1) ↔ (_ ∧ _ ∧ 0<z.2.2 ∧ z.2.2<1)
  constructor <;> rintro ⟨h₀,h₁,h₂,h₃⟩ <;> exact ⟨h₀,h₁,by linarith,by linarith⟩

private theorem swap_cube (z : Sample) : swap z ∈ cube ↔ z ∈ cube := by
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  tauto

private theorem triangle {f : ℝ → ℝ} (hr : ∀ u∈Ioo (0:ℝ) 1, f u ∈ Icc 0 1)
    {z : Sample} (h : z ∈ squareEvent f) : z.2.1 + z.2.2 < 1 := by
  obtain ⟨⟨hu,hx,hy⟩,hF⟩ := h
  obtain ⟨hl,hh⟩ := hr z.1 hu
  have hf (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 1) := DiskCDF.half_le_F hl hh
    (mul_nonneg pi_pos.le hq.1.le) (show π*q ≤ π by nlinarith [mul_pos pi_pos (sub_pos.mpr hq.2)])
  change F (f z.1) (π*z.2.1) + F (f z.1) (π*z.2.2) < π/2 at hF
  have hc : π*(z.2.1+z.2.2) < π*1 := by linarith [hf z.2.1 hx,hf z.2.2 hy]
  exact (mul_lt_mul_iff_of_pos_left pi_pos).mp hc

private theorem mem_half {f : ℝ → ℝ} (hr : ∀ u∈Ioo (0:ℝ) 1, f u ∈ Icc 0 1) (z : Sample) :
    reflect z ∈ squareEvent f ↔ z ∈ event f ∧ z.2.1 < z.2.2 := by
  constructor
  · intro h
    have hin := (refl_cube z).1 h.1
    have ht := triangle hr h
    change z.2.1 + (1-z.2.2) < 1 at ht
    have hlt : z.2.1 < z.2.2 := by linarith
    refine ⟨⟨hin,?_⟩,hlt⟩
    have hv : F (f z.1) (π*z.2.1) + F (f z.1) (π*(1-z.2.2)) < π/2 := h.2
    simpa only [area,Set.mem_ofPred_eq,min_eq_left hlt.le,max_eq_right hlt.le,add_comm] using hv
  · rintro ⟨⟨hc,hv⟩,hxy⟩
    refine ⟨(refl_cube z).2 hc,?_⟩
    change F (f z.1) (π*z.2.1) + F (f z.1) (π*(1-z.2.2)) < π/2
    simpa only [area,Set.mem_ofPred_eq,min_eq_left hxy.le,max_eq_right hxy.le,add_comm] using hv

private theorem event_swap (f : ℝ → ℝ) (z : Sample) : swap z ∈ event f ↔ z ∈ event f := by
  change (swap z ∈ cube ∧ area f (swap z)<π/2) ↔ (z ∈ cube ∧ area f z<π/2)
  rw [swap_cube]
  dsimp [swap,area]
  rw [min_comm z.2.2 z.2.1,max_comm z.2.2 z.2.1]

private theorem event_off_diagonal {f : ℝ → ℝ} (hr : ∀ u∈Ioo (0:ℝ) 1, f u ∈ Icc 0 1)
    {z : Sample} (hz : z ∈ event f) : z.2.1 ≠ z.2.2 := by
  intro he
  obtain ⟨⟨hu,hx,_⟩,hF⟩ := hz
  obtain ⟨hl,hh⟩ := hr z.1 hu
  have hf (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 1) := half_le_F hl hh (mul_nonneg pi_pos.le hq.1.le)
    (show π*q ≤ π by nlinarith [mul_pos pi_pos (sub_pos.mpr hq.2)])
  change F (f z.1) (π*(1-max z.2.1 z.2.2)) + F (f z.1) (π*min z.2.1 z.2.2) < π/2 at hF
  simp only [← he,max_self,min_self] at hF
  have hx' : 1-z.2.1 ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  linarith [hf z.2.1 hx,hf (1-z.2.1) hx']

theorem probability_eq_twice_square {f : ℝ → ℝ} (hf : Measurable f)
    (hr : ∀ u∈Ioo (0:ℝ) 1, f u ∈ Icc 0 1) :
    probability f = 2 * volume.real (squareEvent f) := by
  let A := reflect ⁻¹' squareEvent f
  let B := swap ⁻¹' A
  have hA : MeasurableSet A := preserving_reflect.measurable (squareEvent_measurable hf)
  have hB : MeasurableSet B := preserving_swap.measurable hA
  have ha (z : Sample) : z ∈ A ↔ z ∈ event f ∧ z.2.1<z.2.2 := mem_half hr z
  have hb (z : Sample) : z ∈ B ↔ z ∈ event f ∧ z.2.2<z.2.1 := by
    change swap z ∈ A ↔ _
    rw [ha,event_swap]; rfl
  have he : event f = A ∪ B := by
    ext z
    simp only [Set.mem_union,ha,hb]
    constructor
    · intro hz
      rcases lt_or_gt_of_ne (event_off_diagonal hr hz) with h|h
      · exact Or.inl ⟨hz,h⟩
      · exact Or.inr ⟨hz,h⟩
    · tauto
  have hd : Disjoint A B := Set.disjoint_left.mpr fun {z} haz hbz => (lt_asymm ((ha z).1 haz).2) ((hb z).1 hbz).2
  have hvA : volume A = volume (squareEvent f) := preserving_reflect.measure_preimage (squareEvent_measurable hf).nullMeasurableSet
  have hvB : volume B = volume A := preserving_swap.measure_preimage hA.nullMeasurableSet
  have hcube : volume cube = 1 := by simp [cube,Measure.volume_eq_prod]
  have hfin : volume (squareEvent f) ≠ ∞ := ne_top_of_le_ne_top (by rw [hcube]; simp) (measure_mono Set.inter_subset_left)
  rw [probability,measureReal_def,he,measure_union hd hB,hvB,hvA,ENNReal.toReal_add hfin hfin,measureReal_def,two_mul]

theorem probability_integral {f : ℝ → ℝ} (hf : Measurable f)
    (hr : ∀ u∈Ioo (0:ℝ) 1, f u ∈ Icc 0 1) :
    probability f = 2 * ∫ u in Ioo (0:ℝ) 1, ∫ x in Ioo (0:ℝ) 1, ∫ y in Ioo (0:ℝ) 1,
      if F (f u) (π*x) + F (f u) (π*y) < π/2 then (1:ℝ) else 0 := by
  classical
  let ν := (volume : Measure ℝ).restrict (Ioo 0 1)
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp)
  let T := {z : Sample | F (f z.1) (π*z.2.1) + F (f z.1) (π*z.2.2) < π/2}
  have hT : MeasurableSet T := test_measurable hf
  have hre : ν.prod (ν.prod ν) = volume.restrict cube := by
    simp only [ν,cube,Measure.prod_restrict,Measure.volume_eq_prod]
  have hval : volume.real (squareEvent f) = (ν.prod (ν.prod ν)).real T := by
    rw [hre,measureReal_def,measureReal_def,Measure.restrict_apply hT]
    rw [Set.inter_comm]
    rfl
  let g := T.indicator (fun _ : Sample => (1:ℝ))
  have hg : Integrable g (ν.prod (ν.prod ν)) := (integrable_const 1).indicator hT
  rw [probability_eq_twice_square hf hr, hval, ← integral_indicator_one hT, show (T.indicator 1 : Sample → ℝ) = g from rfl,integral_prod g hg]
  congr 1
  apply integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro u
  have ht' : MeasurableSet (Prod.mk u ⁻¹' T) := hT.preimage measurable_prodMk_left
  have hi : Integrable (fun v : ℝ×ℝ => g (u,v)) (ν.prod ν) :=
    (show Integrable ((Prod.mk u ⁻¹' T).indicator (fun _ : ℝ×ℝ => (1:ℝ))) (ν.prod ν) from
      (integrable_const 1).indicator ht')
  rw [integral_prod _ hi]
  rfl

end DiskDistribution

namespace DiskAnswer
open DiskModel DiskOtherPieces DiskWedge DiskCDF TetraAreas MeasureTheory Real Set









theorem cut_iff {r a b : ℝ} (hr : 0≤r) (hu : r<1) (ha : 0<a) (hb : 0<b) (hab : a+b<π) :
    realizesCut r a b ↔ F r a + F r b < π/2 := by
  have hbounds := other_bounds hr hu ha hb hab
  have hA := inward_area_F hr hu.le ha.le (by linarith) hb.le (by linarith)
  have ht := half_le_F hr hu.le ha.le (by linarith)
  have ht' := half_le_F hr hu.le hb.le (by linarith)
  have hp : 0 < volume.real (inwardWedge r a b) := by rw [hA]; linarith
  rw [← faceInequalities_iff hr hu ha hb hab]
  unfold realizesCut faceInequalities
  simp only [TetraAreas.realizes_iff,hp,hbounds.1.1,hbounds.2.1.1,hbounds.2.2.1,true_and]

theorem physical_eq {f : ℝ→ℝ} (hr : ∀ u∈Ioo (0:ℝ) 1, 0≤f u ∧ f u<1) :
    physicalEvent f = event f := by
  ext z
  by_cases hc : z∈cube
  · obtain ⟨hu,hs,ht⟩ : z.1 ∈ Ioo 0 1 ∧ z.2.1 ∈ Ioo 0 1 ∧ z.2.2 ∈ Ioo 0 1 := hc
    have hy : 0<π*min z.2.1 z.2.2 := mul_pos pi_pos (lt_min hs.1 ht.1)
    have hx : 0<π*(1-max z.2.1 z.2.2) := mul_pos pi_pos (sub_pos.mpr (max_lt hs.2 ht.2))
    have hh := hr z.1 hu
    by_cases heq : z.2.1=z.2.2
    · have hy' : π*min z.2.1 z.2.2 ≤ π := (mul_lt_of_lt_one_right pi_pos ((min_le_left ..).trans_lt hs.2)).le
      have hx' : π*(1-max z.2.1 z.2.2) ≤ π := (mul_lt_of_lt_one_right pi_pos (by linarith [le_max_left z.2.1 z.2.2,hs.1])).le
      have Hu := half_le_F hh.1 hh.2.le hx.le hx'
      have Hl := half_le_F hh.1 hh.2.le hy.le hy'
      have he : π*(1-max z.2.1 z.2.2)+π*min z.2.1 z.2.2=π := by rw [heq,max_self,min_self];ring
      have hn : ¬area f z < π/2 := by unfold area; linarith
      simp [physicalEvent,event,heq,hn]
    · have hg : min z.2.1 z.2.2 < max z.2.1 z.2.2 := lt_of_le_of_ne (min_le_max) (by
        intro h
        apply heq
        exact le_antisymm ((le_max_left ..).trans (h ▸ min_le_right ..)) ((le_max_right ..).trans (h ▸ min_le_left ..)))
      have hsum : π*(1-max z.2.1 z.2.2)+π*min z.2.1 z.2.2<π := by nlinarith [mul_pos pi_pos (sub_pos.mpr hg)]
      simp only [physicalEvent,event,mem_ofPred_eq,mem_inter_iff,area,cut_iff hh.1 hh.2 hx hy hsum]
      tauto
  · simp [event,physicalEvent,hc]

theorem integral_eq {f : ℝ → ℝ} (hf : Measurable f) (hr : ∀ u∈Ioo (0:ℝ) 1, 0≤f u ∧ f u<1) :
    chance f = integralValue f := by
  unfold chance
  rw [physical_eq hr]
  exact DiskDistribution.probability_integral hf fun u hu => ⟨(hr u hu).1,(hr u hu).2.le⟩

theorem models : chance sqrt = integralValue sqrt ∧ chance id = integralValue id ∧ chance sqrt < chance id := by
  have hs (u : ℝ) (h : u∈Ioo (0:ℝ) 1) : 0 ≤ sqrt u ∧ sqrt u<1 :=
    ⟨sqrt_nonneg _,by simpa using (Real.sqrt_lt_sqrt h.1.le h.2)⟩
  have hi (u : ℝ) (h : u∈Ioo (0:ℝ) 1) : 0 ≤ id u ∧ id u<1 := ⟨h.1.le,h.2⟩
  refine ⟨integral_eq continuous_sqrt.measurable hs,integral_eq measurable_id hi,?_⟩
  unfold chance
  rw [physical_eq hs,physical_eq hi]
  exact strict_probability

end DiskAnswer
end OMA.S_mo_284119

open OMA.S_mo_284119

theorem OMA.solution : type_of% @OMA.S_mo_284119.main := by
  exact ⟨fun _ _ _ _ => TetraAreas.realizes_iff,fun _ _ _ => DiskAnswer.cut_iff,
    DiskRadialLaw.radius_law,fun _ hs => DiskRadialLaw.joint_radius_angles hs,DiskAnswer.models⟩
