import OMAStatements.S_mo_106250

namespace OMA.S_mo_106250

namespace CoverageLaw
open Set MeasureTheory Metric
open scoped ENNReal











theorem center_prob {S : Set Plane} (h : volume S ≠ 0) (ht : volume S ≠ ∞) :
    IsProbabilityMeasure (centerLaw S) := by
  constructor
  simp [centerLaw,Measure.smul_apply,ENNReal.inv_mul_cancel h ht]

theorem center_ball (S : Set Plane) (r : ℝ) (x : Plane) :
    centerLaw S (closedBall x r) = overlap S r x := by
  simp [centerLaw,overlap,Measure.smul_apply,Measure.restrict_apply measurableSet_closedBall,
    ENNReal.div_eq_inv_mul,smul_eq_mul]

theorem coverage_integral (μ : Measure Plane) [IsProbabilityMeasure μ] (n : ℕ) (r : ℝ) :
    expected μ n r = ∫⁻ x, 1 - (1-μ (closedBall x r))^n ∂volume := by
  let E := {p : (Fin n → Plane) × Plane | ∃ i,dist (p.1 i) p.2 ≤ r}
  have hE : MeasurableSet E := by
    change MeasurableSet {p : (Fin n → Plane) × Plane | ∃ i,dist (p.1 i) p.2 ≤ r}
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun i => measurableSet_le
      (((measurable_pi_apply i).comp measurable_fst).dist measurable_snd) measurable_const
  let P := Measure.pi fun _ : Fin n => μ
  change (∫⁻ c, volume (Prod.mk c ⁻¹' E) ∂P) = _
  rw [← Measure.prod_apply hE,Measure.prod_apply_symm hE]
  apply lintegral_congr
  intro x
  let Q := Set.pi univ (fun _ : Fin n => (closedBall x r)ᶜ)
  have eq : (fun c => (c,x)) ⁻¹' E = Qᶜ := by
    ext c
    simp [E,Q,Set.mem_pi,Metric.mem_closedBall]
  have hm : MeasurableSet Q := MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_closedBall.compl
  rw [eq,prob_compl_eq_one_sub hm]
  simp [P,Q,Measure.pi_pi,prob_compl_eq_one_sub measurableSet_closedBall]

theorem uniform_integral {S : Set Plane} (h : volume S ≠ 0) (ht : volume S ≠ ∞) (n : ℕ) (r : ℝ) :
    expected (centerLaw S) n r = ∫⁻ x, 1-(1-overlap S r x)^n ∂volume := by
  let := center_prob h ht
  simp only [coverage_integral,center_ball]

end CoverageLaw

namespace CoveragePlane
open CoverageLaw MeasureTheory MeasureTheory.Measure Set Metric Real Filter
open scoped ENNReal Topology

theorem measurable_overlap (S : Set ℂ) (r : ℝ) (hs : volume S ≠ 0) (ht : volume S ≠ ∞) :
    Measurable (overlap S r) := by
  let := center_prob hs ht
  have h := measurable_measure_prodMk_left (ν:=centerLaw S)
    (s:={p : ℂ × ℂ | dist p.2 p.1 ≤ r})
    (measurableSet_le (measurable_snd.dist measurable_fst) measurable_const)
  change Measurable (fun x : ℂ => centerLaw S (closedBall x r)) at h
  simpa only [center_ball] using h

theorem expected_defect {S U : Set ℂ} {r : ℝ} (hs : volume S ≠ 0) (ht : volume S ≠ ∞)
    (hU : MeasurableSet U) (hfin : volume U ≠ ∞)
    (hout : ∀ x ∉ U, overlap S r x = 0) (n : ℕ) :
    volume.real U - (expected (centerLaw S) n r).toReal =
      ∫ x in U, (1-(overlap S r x).toReal)^n := by
  let := center_prob hs ht
  let f := overlap S r
  have mf : Measurable f := measurable_overlap S r hs ht
  have hf (x : ℂ) : f x ≤ 1 := by
    rw [show f x = centerLaw S (closedBall x r) from (center_ball ..).symm]
    exact prob_le_one
  let g := fun x : ℂ => (1-f x)^n
  have mg : Measurable g := (measurable_const.sub mf).pow_const n
  have hg (x : ℂ) : g x ≤ 1 := pow_le_one₀ (bot_le : 0 ≤ (1-f x)) tsub_le_self
  have hout' : (∫⁻ x, 1-g x) = ∫⁻ x in U, 1-g x := by
    rw [← lintegral_indicator hU]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ U
    · simp [hx]
    · simp [hx,g,f,hout x hx]
  have he : expected (centerLaw S) n r = ∫⁻ x in U, 1-g x :=
    (uniform_integral hs ht n r).trans hout'
  have add : expected (centerLaw S) n r + (∫⁻ x in U,g x) = volume U := by
    rw [he,← lintegral_add_left (f:=fun x => 1-g x) (measurable_const.sub mg) g]
    simp only [tsub_add_cancel_of_le (hg _),setLIntegral_one]
  have efin : expected (centerLaw S) n r ≠ ∞ := ne_top_of_le_ne_top hfin (add ▸ le_add_right le_rfl)
  have gfin : (∫⁻ x in U,g x) ≠ ∞ := ne_top_of_le_ne_top hfin (add ▸ le_add_left le_rfl)
  have hreal := congrArg ENNReal.toReal add
  rw [ENNReal.toReal_add efin gfin] at hreal
  change (volume U).toReal - _ = _
  rw [← hreal,add_sub_cancel_left]
  rw [← integral_toReal mg.aemeasurable (Eventually.of_forall fun x => (hg x).trans_lt ENNReal.one_lt_top)]
  apply setIntegral_congr_fun hU
  intro x _
  simp [g,f,ENNReal.toReal_sub_of_le (hf x) ENNReal.one_ne_top]

theorem overlap_radial (R r : ℝ) (z : ℂ) :
    overlap (closedBall 0 R) r z = overlap (closedBall 0 R) r (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  let a : Circle := ⟨z/(‖z‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
      simp [hz])⟩
  let T := _root_.rotation a
  have hz' : T (‖z‖ : ℂ) = z := by
    change z/(‖z‖:ℂ)*(‖z‖:ℂ)=z
    exact div_mul_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr hz)
  have he : T ⁻¹' (closedBall z r ∩ closedBall 0 R) =
      closedBall (‖z‖ : ℂ) r ∩ closedBall 0 R := by
    ext y
    change (dist (T y) z ≤ r ∧ dist (T y) 0 ≤ R) ↔ _
    have hd : dist (T y) z = dist y (‖z‖ : ℂ) := by
      calc
        _ = dist (T y) (T (‖z‖:ℂ)) := congrArg (dist (T y)) hz'.symm
        _ = _ := T.isometry.dist_eq _ _
    simp only [hd, dist_zero_right, LinearIsometryEquiv.norm_map, Set.mem_inter_iff,
      Metric.mem_closedBall]
  unfold overlap
  rw [← T.measurePreserving.measure_preimage (measurableSet_closedBall.inter measurableSet_closedBall).nullMeasurableSet, he]

theorem radial_integral (g : ℝ → ℝ) :
    (∫ z : ℂ, g ‖z‖) = 2*π * ∫ x in Ioi (0:ℝ), x*g x := by
  rw [← Complex.integral_comp_polarCoord_symm,polarCoord_target]
  simp only [Complex.norm_polarCoord_symm,smul_eq_mul]
  have split : (∫ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, p.1*g |p.1|) =
      (∫ x in Ioi (0:ℝ), x*g |x|) * ∫ _ in Ioo (-π) π, (1:ℝ) := by
    rw [← setIntegral_prod_mul,volume_eq_prod]
    simp
  rw [split]
  simp only [integral_const,measureReal_restrict_apply MeasurableSet.univ,Set.univ_inter,
    volume_real_Ioo_of_le (a := -π) (b := π) (by linarith [pi_nonneg]), sub_neg_eq_add,
    ←two_mul,smul_eq_mul,mul_one]
  rw [mul_comm]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi (fun x hx => by rw [abs_of_pos hx])

theorem radial_ball (D : ℝ) (g : ℝ → ℝ) :
    (∫ z in closedBall (0:ℂ) D, g ‖z‖) = 2*π * ∫ x in Ioc (0:ℝ) D, x*g x := by
  classical
  rw [← integral_indicator measurableSet_closedBall]
  have eq : (closedBall (0:ℂ) D).indicator (fun z : ℂ => g ‖z‖) =
      fun z => (Iic D).indicator g ‖z‖ := by
    funext z
    by_cases hz : ‖z‖ ≤ D <;> simp [Set.indicator,Metric.mem_closedBall,dist_zero_right,hz]
  rw [eq,radial_integral]
  congr 1
  have eq' : (fun x : ℝ => x*(Iic D).indicator g x) = (Iic D).indicator (fun x => x*g x) := by
    funext x
    by_cases hx : x ∈ Iic D <;> simp [hx]
  rw [eq',integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
    inter_comm, Ioi_inter_Iic]

theorem disk_volume_real {R : ℝ} (hR : 0≤R) :
    volume.real (closedBall (0:ℂ) R) = π*R^2 := by
  simp [measureReal_def, Complex.volume_closedBall, ENNReal.toReal_ofReal hR, mul_comm]

theorem circle_deficit {R r : ℝ} (hR : 0<R) (hr : 0<r) (n : ℕ) :
    π*(R+r)^2 - (expected (centerLaw (closedBall 0 R)) n r).toReal =
      2*π * ∫ δ in Ioc (0:ℝ) (R+r), (R+r-δ)*
        (1-(overlap (closedBall 0 R) r (((R+r-δ):ℝ):ℂ)).toReal)^n := by
  let D := R+r
  let f := fun x : ℝ => (1-(overlap (closedBall 0 R) r (x:ℂ)).toReal)^n
  have hD : 0<D := add_pos hR hr
  have hvol : volume (closedBall (0:ℂ) R) ≠ 0 := measure_closedBall_pos volume _ hR |>.ne'
  have hout : ∀ x ∉ closedBall (0:ℂ) D, overlap (closedBall 0 R) r x=0 := by
    intro x hx
    unfold overlap
    have dis : closedBall x r ∩ closedBall 0 R = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      apply hx
      exact (dist_triangle x y 0).trans (by
        have hy₁ := hy.1
        have hy₂ := hy.2
        rw [mem_closedBall,dist_comm] at hy₁
        rw [mem_closedBall] at hy₂
        dsimp [D]
        linarith)
    simp [dis]
  have he := expected_defect hvol (measure_closedBall_lt_top.ne) measurableSet_closedBall
    (measure_closedBall_lt_top.ne) hout n
  rw [disk_volume_real hD.le] at he
  change π*D^2-_ = 2*π * ∫ δ in Ioc (0:ℝ) D, (D-δ)*f (D-δ)
  rw [he]
  have rad : (∫ x in closedBall (0:ℂ) D, (1-(overlap (closedBall 0 R) r x).toReal)^n) =
      ∫ x in closedBall (0:ℂ) D, f ‖x‖ := by
    apply setIntegral_congr_fun measurableSet_closedBall
    intro x _
    change (1-(overlap (closedBall 0 R) r x).toReal)^n = _
    exact congrArg (fun a : ℝ≥0∞ => (1-a.toReal)^n) (overlap_radial R r x)
  rw [rad,radial_ball]
  congr 1
  rw [← intervalIntegral.integral_of_le hD.le,← intervalIntegral.integral_of_le hD.le]
  simpa only [sub_self,sub_zero] using
    (intervalIntegral.integral_comp_sub_left (a:=0) (b:=D) (f:=fun x => x*f x) D).symm

end CoveragePlane

open Filter Set MeasureTheory Real
open scoped Topology
namespace CoverageAsymptotic

noncomputable def scale (a : ℝ) (n : ℕ) : ℝ := ((n : ℝ)^(1/a : ℝ))⁻¹

private theorem scale_pos {a : ℝ} {n : ℕ} (hn : 0 < n) : 0 < scale a n := by
  unfold scale; positivity

private theorem rescale_power {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (n : ℕ) :
    (scale a n * t)^a = t^a / n := by
  rw [Real.mul_rpow (by unfold scale; positivity) ht.le]
  rw [scale, Real.inv_rpow (by positivity : (0:ℝ) ≤ (n:ℝ)^(1/a : ℝ)),
    ← Real.rpow_mul (Nat.cast_nonneg n), one_div_mul_cancel ha.ne', Real.rpow_one, div_eq_inv_mul]

private theorem scale_limit {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    Tendsto (fun n => scale a n * t) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hh := ((tendsto_rpow_atTop (show 0 < 1/a by positivity)).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    simpa only [zero_mul,scale,Pi.inv_apply,Function.comp_apply] using hh.mul_const t
  · filter_upwards [eventually_gt_atTop 0] with n hn using mul_pos (scale_pos hn) ht

/-- A missing coefficient denotes divergence of the cap-to-power ratio to positive infinity. -/
def CapAt (a : ℝ) (b : Option ℝ) (f : ℝ → ℝ) : Prop :=
  match b with
  | some v => 0 < v ∧ Tendsto (fun x => f x / x^a) (𝓝[>] 0) (𝓝 v)
  | none => Tendsto (fun x => f x / x^a) (𝓝[>] 0) atTop

noncomputable def kernel (a : ℝ) (b : Option ℝ) (t : ℝ) : ℝ :=
  match b with
  | some v => Real.exp (-v * t^a)
  | none => 0

noncomputable def coefficient (a : ℝ) (b : Option ℝ) : ℝ :=
  match b with
  | some v => v^(-1/a : ℝ) * Real.Gamma (1/a+1)
  | none => 0

private theorem power_exp_le {x : ℝ} (hx : x ≤ 1) (n : ℕ) :
    (1-x)^n ≤ Real.exp (-(n:ℝ)*x) := by
  rw [show -(n:ℝ)*x = n*(-x) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-x)]) _

theorem pointwise {a r t : ℝ} {b : Option ℝ} {f : ℝ → ℝ}
    (ha : 0 < a) (hr : 0 < r) (ht : 0 < t) (hb : CapAt a b f)
    (hf : ∀ x ∈ Ioc 0 r, f x ≤ 1) :
    Tendsto (fun n => (1 - f (scale a n * t))^n) atTop (𝓝 (kernel a b t)) := by
  have hscale := scale_limit ha ht
  have hthin : ∀ᶠ n in atTop, scale a n*t ∈ Ioc 0 r := by
    filter_upwards [(tendsto_nhdsWithin_iff.mp hscale).2, (tendsto_nhdsWithin_iff.mp hscale).1.eventually_lt_const hr] with n hn hlt
    exact ⟨hn, hlt.le⟩
  have eqn : (fun n : ℕ => t^a * (f (scale a n*t) / (scale a n*t)^a)) =ᶠ[atTop]
      (fun n => (n:ℝ)*f (scale a n*t)) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [rescale_power ha ht n]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos ht a)]
  cases b with
  | some v =>
    have hv := (hb.2.comp hscale).const_mul (t^a)
    have hh := (hv.congr' eqn).neg
    have hh' : Tendsto (fun n : ℕ => (n:ℝ)*(-f (scale a n*t))) atTop (𝓝 (-v*t^a)) := by
      simpa only [mul_neg, neg_mul, mul_comm v (t^a)] using hh
    simpa [kernel, sub_eq_add_neg] using Real.tendsto_one_add_pow_exp_of_tendsto hh'
  | none =>
    have hh := (hb.comp hscale).const_mul_atTop (Real.rpow_pos_of_pos ht a)
    have hh' := Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp (hh.congr' eqn))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => 0)
      (h := fun n : ℕ => Real.exp (-(n:ℝ)*f (scale a n*t))) tendsto_const_nhds ?_ ?_ ?_
    · simpa only [kernel,Function.comp_def,neg_mul] using hh'
    · filter_upwards [hthin] with n hn using pow_nonneg (sub_nonneg.mpr (hf _ hn)) n
    · filter_upwards [hthin] with n hn using power_exp_le (hf _ hn) n

noncomputable def rescaled (a r : ℝ) (f J : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (Ioc 0 r).indicator (fun x => J x * (1-f x)^n) (scale a n*t)

private theorem dominated {a r c K : ℝ} {f J : ℝ → ℝ}
    (ha : 0 < a) (hK : 0 ≤ K) (hf : ∀ x ∈ Ioc 0 r, f x ≤ 1)
    (hl : ∀ x ∈ Ioc 0 r, c*x^a ≤ f x) (hJ : ∀ x ∈ Ioc 0 r, |J x| ≤ K)
    {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    ‖rescaled a r f J n t‖ ≤ K*Real.exp (-c*t^a) := by
  unfold rescaled
  by_cases hx : scale a n*t ∈ Ioc 0 r
  · rw [Set.indicator_of_mem hx,Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg (sub_nonneg.mpr (hf _ hx)) _)]
    apply mul_le_mul (hJ _ hx) _ (pow_nonneg (sub_nonneg.mpr (hf _ hx)) n) hK
    refine (power_exp_le (hf _ hx) n).trans (Real.exp_le_exp.mpr ?_)
    have h := mul_le_mul_of_nonneg_left (hl _ hx) (Nat.cast_nonneg n)
    rw [rescale_power ha ht] at h
    have h' : (n:ℝ) * (c*(t^a/n)) = c*t^a := by
      field_simp [Nat.cast_ne_zero.mpr hn.ne']
    linarith
  · rw [Set.indicator_of_notMem hx, norm_zero]
    positivity

private theorem envelope_integrable {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (K : ℝ) :
    IntegrableOn (fun t : ℝ => K*Real.exp (-c*t^a)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (by norm_num) ha hc
  unfold IntegrableOn
  simpa only [Real.rpow_zero,one_mul] using h.const_mul K

private theorem rescaled_integral {a r : ℝ} (f J : ℝ → ℝ) {n : ℕ} (hn : 0 < n) :
    (∫ t in Ioi (0:ℝ), rescaled a r f J n t) =
      (n:ℝ)^(1/a : ℝ) * ∫ x in Ioc 0 r, J x * (1-f x)^n := by
  unfold rescaled
  rw [integral_comp_mul_left_Ioi _ 0 (scale_pos hn),mul_zero, integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc]
  simp only [Set.inter_eq_self_of_subset_left (show Ioc 0 r ⊆ Ioi 0 from fun _ h => h.1),scale,inv_inv,smul_eq_mul]

theorem boundary_slice {a r c K J₀ : ℝ} {b : Option ℝ} {f J : ℝ → ℝ}
    (ha : 0 < a) (hr : 0 < r) (hc : 0 < c) (hK : 0 ≤ K)
    (mf : Measurable f) (mJ : Measurable J)
    (hf : ∀ x ∈ Ioc 0 r, f x ≤ 1) (hl : ∀ x ∈ Ioc 0 r, c*x^a ≤ f x)
    (hJ : ∀ x ∈ Ioc 0 r, |J x| ≤ K) (hb : CapAt a b f)
    (hJ₀ : Tendsto J (𝓝[>] 0) (𝓝 J₀)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(1/a : ℝ) * ∫ x in Ioc 0 r, J x * (1-f x)^n)
      atTop (𝓝 (J₀ * coefficient a b)) := by
  have hm (n : ℕ) : Measurable (rescaled a r f J n) :=
    ((mJ.mul ((measurable_const.sub mf).pow_const n)).indicator measurableSet_Ioc).comp
      (measurable_const.mul measurable_id)
  have hpt (t : ℝ) (ht : 0 < t) : Tendsto (fun n => rescaled a r f J n t)
      atTop (𝓝 (J₀ * kernel a b t)) := by
    have hscale := scale_limit ha ht
    apply ((hJ₀.comp hscale).mul (pointwise ha hr ht hb hf)).congr'
    filter_upwards [(tendsto_nhdsWithin_iff.mp hscale).2, (tendsto_nhdsWithin_iff.mp hscale).1.eventually_lt_const hr] with n hn hlt
    exact (Set.indicator_of_mem (show scale a n*t ∈ Ioc 0 r from ⟨hn,hlt.le⟩) (fun x => J x*(1-f x)^n)).symm
  have hconv := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioi (0:ℝ))) (F := rescaled a r f J) (f := fun t => J₀ * kernel a b t)
    (fun t => K*Real.exp (-c*t^a))
    (Eventually.of_forall fun n => (hm n).aestronglyMeasurable)
    ((eventually_gt_atTop 0).mono (fun n hn => (ae_restrict_mem measurableSet_Ioi).mono
      (fun t ht => dominated ha hK hf hl hJ hn ht)))
    (envelope_integrable ha hc K)
    ((ae_restrict_mem measurableSet_Ioi).mono (fun t ht => hpt t ht))
  have hconst : (∫ t in Ioi (0:ℝ), J₀ * kernel a b t) = J₀ * coefficient a b := by
    rw [integral_const_mul]
    cases b with
    | none => simp [kernel,coefficient]
    | some v => simp only [kernel, coefficient, integral_exp_neg_mul_rpow ha hb.1]
  rw [hconst] at hconv
  exact hconv.congr' ((eventually_gt_atTop 0).mono fun n hn => rescaled_integral f J hn)

theorem boundary {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) [IsFiniteMeasure μ]
    {a r c K : ℝ} (f J : Θ → ℝ → ℝ) (b : Θ → Option ℝ) (J₀ : Θ → ℝ)
    (ha : 0 < a) (hr : 0 < r) (hc : 0 < c) (hK : 0 ≤ K)
    (mf : Measurable (Function.uncurry f)) (mJ : Measurable (Function.uncurry J))
    (hf : ∀ᵐ θ ∂μ, ∀ x ∈ Ioc 0 r, f θ x ≤ 1)
    (hl : ∀ᵐ θ ∂μ, ∀ x ∈ Ioc 0 r, c*x^a ≤ f θ x)
    (hJ : ∀ᵐ θ ∂μ, ∀ x ∈ Ioc 0 r, |J θ x| ≤ K)
    (hb : ∀ᵐ θ ∂μ, CapAt a (b θ) (f θ))
    (hJ₀ : ∀ᵐ θ ∂μ, Tendsto (J θ) (𝓝[>] 0) (𝓝 (J₀ θ))) :
    Tendsto (fun n : ℕ => (n:ℝ)^(1/a : ℝ) * ∫ θ, (∫ x in Ioc 0 r, J θ x * (1-f θ x)^n) ∂μ)
      atTop (𝓝 (∫ θ, J₀ θ * coefficient a (b θ) ∂μ)) := by
  let A (n : ℕ) (θ : Θ) := (n:ℝ)^(1/a : ℝ) * ∫ x in Ioc 0 r, J θ x * (1-f θ x)^n
  have meas (n : ℕ) : AEStronglyMeasurable (A n) μ := by
    have h : Measurable (fun p : Θ × ℝ => J p.1 p.2 * (1-f p.1 p.2)^n) :=
      mJ.mul ((measurable_const.sub mf).pow_const n)
    exact (h.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 r))).const_mul _
      |>.aestronglyMeasurable
  have hpt : ∀ᵐ θ ∂μ, Tendsto (fun n => A n θ) atTop (𝓝 (J₀ θ * coefficient a (b θ))) := by
    filter_upwards [hf,hl,hJ,hb,hJ₀] with θ h1 h2 h3 h4 h5
    exact boundary_slice ha hr hc hK (mf.comp (measurable_const.prodMk measurable_id))
      (mJ.comp (measurable_const.prodMk measurable_id)) h1 h2 h3 h4 h5
  let D := ∫ t in Ioi (0:ℝ), K*Real.exp (-c*t^a)
  have hdom : ∀ᶠ n in atTop, ∀ᵐ θ ∂μ, ‖A n θ‖ ≤ D := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    filter_upwards [hf,hl,hJ] with θ h1 h2 h3
    dsimp only [A]
    rw [← rescaled_integral (f θ) (J θ) hn]
    exact norm_integral_le_of_norm_le (envelope_integrable ha hc K) <|
      (ae_restrict_mem measurableSet_Ioi).mono (fun t ht => dominated ha hK h1 h2 h3 hn ht)
  have main := tendsto_integral_filter_of_dominated_convergence (μ := μ) (F := A)
    (fun _ => D) (Eventually.of_forall meas) hdom (integrable_const D) hpt
  simpa only [A,integral_const_mul] using main

end CoverageAsymptotic

namespace CoverageCircle

open Real Set MeasureTheory Filter
open scoped Topology Interval ENNReal
noncomputable section

def disk (a R : ℝ) : Set (ℝ × ℝ) := {p | (p.1-a)^2+p.2^2 ≤ R^2}
private def odisk (a R : ℝ) : Set (ℝ × ℝ) := {p | (p.1-a)^2+p.2^2 < R^2}

def overlap (R r δ : ℝ) : ℝ := volume.real (disk 0 R ∩ disk (R+r-δ) r)

def cap (R h : ℝ) : ℝ := ∫ t in (0:ℝ)..h, 2*sqrt (t*(2*R-t))

private theorem sphere_null (a R : ℝ) :
    volume {p : ℝ×ℝ | (p.1-a)^2+p.2^2 = R^2} = 0 := by
  have hm : MeasurableSet {p : ℝ×ℝ | (p.1-a)^2+p.2^2 = R^2} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  rw [Measure.volume_eq_prod,Measure.prod_apply hm]
  apply lintegral_eq_zero_of_ae_eq_zero
  apply Eventually.of_forall
  intro x
  let v := R^2 - (x-a)^2
  have hs : (Prod.mk x ⁻¹' {p : ℝ×ℝ | (p.1-a)^2+p.2^2=R^2}) ⊆
      {sqrt v,-sqrt v} := by
    intro y hy
    change (x-a)^2+y^2=R^2 at hy
    have hh : y^2=v := by dsimp [v]; linarith
    have hv : 0 ≤ v := hh ▸ sq_nonneg y
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp (hh.trans (Real.sq_sqrt hv).symm))
  have hn : (volume : Measure ℝ) ({sqrt v,-sqrt v} : Set ℝ) = 0 :=
    (Set.Finite.insert _ (Set.finite_singleton _)).measure_zero volume
  exact measure_mono_null hs hn

private theorem disk_ae (a R : ℝ) : disk a R =ᵐ[volume] odisk a R := by
  filter_upwards [compl_mem_ae_iff.mpr (sphere_null a R)] with p hp
  change ¬ ((p.1-a)^2+p.2^2=R^2) at hp
  exact propext (le_iff_lt_or_eq.trans (or_iff_left hp))

private def height (R r d x : ℝ) := min (sqrt (R^2-x^2)) (sqrt (r^2-(x-d)^2))

private theorem continuous_height (R r d : ℝ) : Continuous (height R r d) := by
  unfold height
  fun_prop

private theorem abs_lt_sqrt_iff (y v : ℝ) : |y| < sqrt v ↔ y^2 < v := by
  constructor
  · intro h
    have hv : 0 < sqrt v := (abs_nonneg y).trans_lt h
    have hs := Real.sq_sqrt (sqrt_pos.mp hv).le
    nlinarith [sq_abs y, mul_nonneg (sub_nonneg.mpr h.le) (abs_nonneg y),
      mul_pos (sub_pos.mpr h) hv]
  · intro h
    exact Real.lt_sqrt_of_sq_lt (by rwa [sq_abs])

private theorem open_lens (R r δ : ℝ) (hR : 0 < R) (hr : 0 < r) :
    odisk 0 R ∩ odisk (R+r-δ) r =
      regionBetween (fun x => -height R r (R+r-δ) x) (height R r (R+r-δ)) (Icc (R-δ) R) := by
  ext ⟨x,y⟩
  change ((x-0)^2+y^2<R^2 ∧ (x-(R+r-δ))^2+y^2<r^2) ↔
    (R-δ ≤ x ∧ x ≤ R) ∧ -height R r (R+r-δ) x < y ∧ y < height R r (R+r-δ) x
  rw [← abs_lt,height,lt_min_iff,abs_lt_sqrt_iff,abs_lt_sqrt_iff]
  constructor
  · rintro ⟨h1,h2⟩
    have hx : x ≤ R := by nlinarith [sq_nonneg y,sq_nonneg (x-R)]
    have hd : R-δ ≤ x := by nlinarith [sq_nonneg y,sq_nonneg (R-δ-x)]
    exact ⟨⟨hd,hx⟩,by linarith,by linarith⟩
  · rintro ⟨_,h1,h2⟩
    exact ⟨by linarith,by linarith⟩

/-- The area of the actual closed-disk intersection, as its integral of vertical widths. -/
theorem area_integral {R r δ : ℝ} (hR : 0<R) (hr : 0<r) (hδ : 0≤δ) :
    overlap R r δ = ∫ x in (R-δ)..R, 2*height R r (R+r-δ) x := by
  let H := height R r (R+r-δ)
  have hH : Continuous H := continuous_height _ _ _
  have hh (x) : 0 ≤ H x := le_min (sqrt_nonneg _) (sqrt_nonneg _)
  have hA : (disk 0 R ∩ disk (R+r-δ) r : Set (ℝ×ℝ)) =ᵐ[volume] (odisk 0 R ∩ odisk (R+r-δ) r : Set (ℝ×ℝ)) := by
    filter_upwards [disk_ae 0 R,disk_ae (R+r-δ) r] with p h1 h2
    exact propext (and_congr (iff_of_eq h1) (iff_of_eq h2))
  unfold overlap
  rw [measureReal_def,measure_congr hA,open_lens _ _ _ hR hr,Measure.volume_eq_prod]
  change ((volume.prod volume) (regionBetween (-H) H (Icc (R-δ) R))).toReal = _
  rw [volume_regionBetween_eq_integral (μ := (volume : Measure ℝ)) (s := Icc (R-δ) R) hH.neg.integrableOn_Icc hH.integrableOn_Icc measurableSet_Icc
      (fun x _ => neg_le_self (hh x))]
  have he : (H - fun x => -H x) = fun x => 2*H x := by ext x; simp; ring
  change (ENNReal.ofReal (∫ x in Icc (R-δ) R, (H - fun x => - H x) x)).toReal = _
  rw [he,ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc (fun x _ => mul_nonneg (by norm_num) (hh x))),
    integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le (by linarith)]

private theorem integral_sqrt (h : ℝ) :
    (∫ t in (0:ℝ)..h, sqrt t) = (2/3)*h^(3/2:ℝ) := by
  simp_rw [Real.sqrt_eq_rpow]
  rw [integral_rpow (Or.inl (by norm_num))]
  norm_num
  ring

theorem cap_bounds {R h : ℝ} (hh : 0≤h) :
    (4/3)*sqrt (2*R-h)*h^(3/2:ℝ) ≤ cap R h ∧
    cap R h ≤ (4/3)*sqrt (2*R)*h^(3/2:ℝ) := by
  have hc (v : ℝ) : IntervalIntegrable (fun t : ℝ => (2*sqrt v)*sqrt t) volume 0 h :=
    (by fun_prop : Continuous (fun t : ℝ => (2*sqrt v)*sqrt t)).intervalIntegrable ..
  have hc' : IntervalIntegrable (fun t : ℝ => 2*sqrt (t*(2*R-t))) volume 0 h :=
    (by fun_prop : Continuous (fun t : ℝ => 2*sqrt (t*(2*R-t)))).intervalIntegrable ..
  have hi (v : ℝ) : (∫ t in (0:ℝ)..h, (2*sqrt v)*sqrt t) = (4/3)*sqrt v*h^(3/2:ℝ) := by
    rw [intervalIntegral.integral_const_mul,integral_sqrt]
    ring
  rw [← hi,← hi,cap]
  constructor
  · apply intervalIntegral.integral_mono_on hh (hc _) hc'
    intro t ht
    rw [Real.sqrt_mul ht.1]
    have hs := Real.sqrt_le_sqrt (show 2*R-h ≤ 2*R-t by linarith [ht.2])
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (sqrt_nonneg t)]
  · apply intervalIntegral.integral_mono_on hh hc' (hc _)
    intro t ht
    rw [Real.sqrt_mul ht.1]
    have hs := Real.sqrt_le_sqrt (show 2*R-t ≤ 2*R by linarith [ht.1])
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (sqrt_nonneg t)]

theorem cap_limit (R : ℝ) :
    Tendsto (fun h => cap R h / h^(3/2:ℝ)) (𝓝[>] 0) (𝓝 ((4/3)*sqrt (2*R))) := by
  have hlo : Tendsto (fun h : ℝ => (4/3)*sqrt (2*R-h)) (𝓝[>] 0) (𝓝 ((4/3)*sqrt (2*R))) := by
    have hcont : Continuous (fun h : ℝ => (4/3)*sqrt (2*R-h)) := by fun_prop
    simpa only [sub_zero] using (hcont.continuousAt (x := 0)).continuousWithinAt.tendsto (s := Ioi (0:ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0<h)
    exact (le_div_iff₀ (rpow_pos_of_pos hh _)).mpr (cap_bounds hh.le).1
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0<h)
    exact (div_le_iff₀ (rpow_pos_of_pos hh _)).mpr (cap_bounds hh.le).2

/-- Fraction of the overlap's axial width belonging to the cap of the first disk. -/
def depthRatio (R r δ : ℝ) := (2*r-δ)/(2*(R+r-δ))

theorem overlap_caps {R r δ : ℝ} (hR : 0<R) (hr : 0<r) (hδ : 0≤δ)
    (hδR : δ<R) (hδr : δ<r) :
    overlap R r δ = cap R (δ*depthRatio R r δ) + cap r (δ*depthRatio r R δ) := by
  let d := R+r-δ
  let u := δ*depthRatio R r δ
  let v := δ*depthRatio r R δ
  let b := R-u
  have hd : 0<d := by dsimp [d]; linarith
  have hud : u*(2*d) = δ*(2*r-δ) := by
    change (δ*((2*r-δ)/(2*d)))*(2*d) = _
    rw [mul_assoc,div_mul_cancel₀ _ (by positivity)]
  have hvd : v*(2*d) = δ*(2*R-δ) := by
    dsimp [v,depthRatio,d]
    rw [add_comm r R]
    rw [mul_assoc,div_mul_cancel₀ _ (by dsimp [d] at hd; positivity)]
  have hs : u+v = δ := by dsimp [d] at hud hvd hd; nlinarith
  have hu : 0 ≤ u := by dsimp [u,depthRatio]; exact mul_nonneg hδ (div_nonneg (by linarith) (by linarith))
  have hv : 0 ≤ v := by dsimp [v,depthRatio]; exact mul_nonneg hδ (div_nonneg (by linarith) (by linarith))
  have hb : R-δ ≤ b := by dsimp [b]; linarith
  have hb' : b ≤ R := by dsimp [b]; linarith
  have eq (x : ℝ) : r^2-(x-d)^2-(R^2-x^2) = 2*d*(x-b) := by
    dsimp [b,d] at *
    nlinarith only [hud]
  have low : (∫ x in (R-δ)..b, 2*height R r d x) = cap r v := by
    calc
      _ = ∫ x in (R-δ)..b, (fun t => 2*sqrt (t*(2*r-t))) (x-(R-δ)) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hb] at hx
        have hg : r^2-(x-d)^2 ≤ R^2-x^2 := by
          linarith [eq x, mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 2*d) (sub_nonpos.mpr hx.2)]
        change 2*min (sqrt (R^2-x^2)) (sqrt (r^2-(x-d)^2)) = 2*sqrt ((x-(R-δ))*(2*r-(x-(R-δ))))
        rw [min_eq_right (sqrt_le_sqrt hg)]
        dsimp [d]
        congr 2
        ring
      _ = _ := by
        rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ => 2*sqrt (t*(2*r-t))) (R-δ),sub_self,show b-(R-δ)=v by dsimp [b]; linarith]
        rfl
  have high : (∫ x in b..R, 2*height R r d x) = cap R u := by
    calc
      _ = ∫ x in b..R, (fun t => 2*sqrt (t*(2*R-t))) (R-x) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hb'] at hx
        have hg : R^2-x^2 ≤ r^2-(x-d)^2 := by
          linarith [eq x, mul_nonneg (by linarith : 0 ≤ 2*d) (sub_nonneg.mpr hx.1)]
        change 2*min (sqrt (R^2-x^2)) (sqrt (r^2-(x-d)^2)) = 2*sqrt ((R-x)*(2*R-(R-x)))
        rw [min_eq_left (sqrt_le_sqrt hg)]
        congr 2
        ring
      _ = _ := by
        rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => 2*sqrt (t*(2*R-t))) R,sub_self,show R-b=u by dsimp [b]; ring]
        rfl
  have hc : Continuous (fun x => 2*height R r d x) := continuous_const.mul (continuous_height ..)
  rw [area_integral hR hr hδ]
  change (∫ x in (R-δ)..R, 2*height R r d x) = cap R u + cap r v
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (R-δ) b)
    (hc.intervalIntegrable b R),low,high,add_comm]

private theorem ratio_limit {R r : ℝ} (hR : 0<R) (hr : 0<r) :
    Tendsto (depthRatio R r) (𝓝[>] 0) (𝓝 (r/(R+r))) := by
  have h : ContinuousAt (depthRatio R r) 0 := by unfold depthRatio; fun_prop (disch := linarith)
  have he : depthRatio R r 0 = r/(R+r) := by
    simp only [depthRatio,sub_zero]
    field_simp [show R+r ≠ 0 by linarith]
  rw [← he]
  exact h.continuousWithinAt

private theorem piece_limit {R r : ℝ} (hR : 0<R) (hr : 0<r) :
    Tendsto (fun δ => cap R (δ*depthRatio R r δ) / δ^(3/2:ℝ)) (𝓝[>] 0)
      (𝓝 ((4/3)*sqrt (2*R)*(r/(R+r))^(3/2:ℝ))) := by
  have hw := ratio_limit hR hr
  have hwpos := hw.eventually_const_lt (div_pos hr (by linarith))
  have hh : Tendsto (fun δ => δ*depthRatio R r δ) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (tendsto_id.mono_left nhdsWithin_le_nhds).mul hw
    · filter_upwards [self_mem_nhdsWithin,hwpos] with δ (hδ : 0<δ) h
      exact mul_pos hδ h
  have h := ((cap_limit R).comp hh).mul (hw.rpow_const (Or.inr (by norm_num : 0≤(3/2:ℝ))))
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin,hwpos] with δ (hδ : 0<δ) hp
  dsimp only [Function.comp_apply]
  rw [Real.mul_rpow hδ.le hp.le]
  field_simp [ne_of_gt (rpow_pos_of_pos hp (3/2:ℝ))]

private theorem tangent_constant {R r : ℝ} (hR : 0<R) (hr : 0<r) :
    (4/3)*sqrt (2*R)*(r/(R+r))^(3/2:ℝ) + (4/3)*sqrt (2*r)*(R/(r+R))^(3/2:ℝ) =
      (4*sqrt 2/3)*sqrt (R*r/(R+r)) := by
  have he (a : ℝ) (ha : 0<a) : a^(3/2:ℝ) = a*sqrt a := by
    rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add ha,Real.rpow_one,Real.sqrt_eq_rpow]
  rw [add_comm r R,he _ (div_pos hr (by linarith)),he _ (div_pos hR (by linarith)),
    sqrt_mul (by norm_num : (0:ℝ)≤2),sqrt_mul (by norm_num : (0:ℝ)≤2),
    sqrt_div hr.le,sqrt_div hR.le,sqrt_div (mul_nonneg hR.le hr.le),sqrt_mul hR.le]
  field_simp [show R+r ≠ 0 by linarith, (sqrt_pos.mpr (show 0<R+r by linarith)).ne']
  ring

/-- The leading area of two planar disks approaching external tangency from inside. -/
theorem tangent_limit {R r : ℝ} (hR : 0<R) (hr : 0<r) :
    Tendsto (fun δ => overlap R r δ / δ^(3/2:ℝ)) (𝓝[>] 0)
      (𝓝 ((4*sqrt 2/3)*sqrt (R*r/(R+r)))) := by
  rw [← tangent_constant hR hr]
  apply ((piece_limit hR hr).add (piece_limit hr hR)).congr'
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds] with δ (hδ : 0<δ) hdR hdr
  rw [overlap_caps hR hr hδ.le hdR hdr,add_div]

theorem measurable_overlap (R r : ℝ) : Measurable (overlap R r) := by
  let S : Set (ℝ × (ℝ × ℝ)) :=
    {p | (p.2.1-0)^2+p.2.2^2 ≤ R^2 ∧ (p.2.1-(R+r-p.1))^2+p.2.2^2 ≤ r^2}
  have hm : MeasurableSet S := by
    change MeasurableSet ({p : ℝ×(ℝ×ℝ) | (p.2.1-0)^2+p.2.2^2 ≤ R^2} ∩ {p | (p.2.1-(R+r-p.1))^2+p.2.2^2 ≤ r^2})
    exact (measurableSet_le (by fun_prop) measurable_const).inter (measurableSet_le (by fun_prop) measurable_const)
  exact (measurable_measure_prodMk_left (ν := (volume : Measure (ℝ×ℝ))) hm).ennreal_toReal

theorem continuousOn_overlap {R r : ℝ} (hR : 0<R) (hr : 0<r) :
    ContinuousOn (overlap R r) (Ici 0) := by
  let f := fun (δ x : ℝ) => 2*height R r (R+r-δ) x
  have hf : Continuous f.uncurry := by dsimp [f,Function.uncurry,height]; fun_prop
  have hc : Continuous (fun δ => -∫ x in R..(R-δ), f δ x) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf
      (continuous_const.sub continuous_id)).neg
  apply hc.continuousOn.congr
  intro δ hδ
  rw [area_integral hR hr hδ,intervalIntegral.integral_symm]

theorem overlap_pos {R r δ : ℝ} (hR : 0<R) (hr : 0<r) (hδ : 0<δ) (hle : δ≤R+r) :
    0 < overlap R r δ := by
  rw [area_integral hR hr hδ.le]
  apply intervalIntegral.integral_pos (by linarith) (continuous_const.mul (continuous_height ..)).continuousOn
  · intro x _
    exact mul_nonneg (by norm_num) (le_min (sqrt_nonneg _) (sqrt_nonneg _))
  · let t := (R+r-δ)/(R+r)
    have ht : 0≤t := div_nonneg (sub_nonneg.mpr hle) (by linarith)
    have ht' : t<1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hd : t*(R+r)=R+r-δ := div_mul_cancel₀ _ (by linarith)
    have hx : t*R-(R+r-δ) = -(t*r) := by linarith only [hd]
    have hxr := mul_lt_of_lt_one_left hR ht'
    have hxs := mul_lt_of_lt_one_left hr ht'
    refine ⟨t*R,⟨by linarith only [hx,hxs],hxr.le⟩,mul_pos (by norm_num) (lt_min ?_ ?_)⟩
    · apply sqrt_pos.mpr
      nlinarith only [mul_pos (sub_pos.mpr hxr) (add_pos_of_pos_of_nonneg hR (mul_nonneg ht hR.le))]
    · apply sqrt_pos.mpr
      rw [hx]
      nlinarith only [mul_pos (sub_pos.mpr hxs) (add_pos_of_pos_of_nonneg hr (mul_nonneg ht hr.le))]

private theorem complex_disk_preimage (a : ℝ) {R : ℝ} (hR : 0≤R) :
    Complex.measurableEquivRealProd ⁻¹' disk a R = Metric.closedBall (a:ℂ) R := by
  ext z
  change (z.re-a)^2+z.im^2 ≤ R^2 ↔ dist z (a:ℂ) ≤ R
  rw [dist_eq_norm,Complex.norm_eq_sqrt_sq_add_sq,Real.sqrt_le_iff]
  simp [hR]

private theorem measurable_disk (a R : ℝ) : MeasurableSet (disk a R) :=
  measurableSet_le (by fun_prop) measurable_const

/-- The planar lens expressed with the usual Euclidean distance on the complex plane. -/
theorem complex_overlap {R r : ℝ} (hR : 0≤R) (hr : 0≤r) (d : ℝ) :
    volume.real (Metric.closedBall (0:ℂ) R ∩ Metric.closedBall (d:ℂ) r) =
      overlap R r (R+r-d) := by
  unfold overlap
  rw [show R+r-(R+r-d)=d by ring, measureReal_def, measureReal_def,
    ← Complex.volume_preserving_equiv_real_prod.measure_preimage ((measurable_disk 0 R).inter (measurable_disk d r)).nullMeasurableSet,
    Set.preimage_inter,complex_disk_preimage 0 hR,complex_disk_preimage d hr,Complex.ofReal_zero]

theorem complex_overlap_volume {R r : ℝ} (hR : 0≤R) (hr : 0≤r) (d : ℝ) :
    volume (Metric.closedBall (0:ℂ) R ∩ Metric.closedBall (d:ℂ) r) =
      ENNReal.ofReal (overlap R r (R+r-d)) := by
  rw [← complex_overlap hR hr d,measureReal_def,ENNReal.ofReal_toReal]
  exact ne_top_of_le_ne_top (isCompact_closedBall (0:ℂ) R).measure_lt_top.ne (measure_mono inter_subset_left)


end
end CoverageCircle

namespace CoverageCircleBound
open Set MeasureTheory Real Metric Filter
open scoped Topology ENNReal

noncomputable def fraction (R r δ : ℝ) : ℝ :=
  (CoverageLaw.overlap (closedBall (0:ℂ) R) r ((R+r-δ : ℝ) : ℂ)).toReal

private theorem circle_area (x : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    (volume (closedBall x r)).toReal = r^2 * Real.pi := by
  simp [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr]

theorem fraction_le_one {R : ℝ} (hR : 0 < R) (r δ : ℝ) : fraction R r δ ≤ 1 := by
  rw [fraction,CoverageLaw.overlap,ENNReal.toReal_div,circle_area 0 hR.le]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [one_mul, ← circle_area 0 hR.le]
  exact ENNReal.toReal_mono measure_closedBall_lt_top.ne (measure_mono inter_subset_right)

theorem measurable_fraction {R : ℝ} (hR : 0 < R) (r : ℝ) : Measurable (fraction R r) := by
  have hm := CoveragePlane.measurable_overlap (closedBall (0:ℂ) R) r (measure_closedBall_pos volume 0 hR).ne' measure_closedBall_lt_top.ne
  exact (hm.ennreal_toReal).comp (Complex.continuous_ofReal.measurable.comp
    (measurable_const.sub measurable_id))

theorem inscribed {R r δ : ℝ} (hR : 0 < R) (hr : 0 < r) (hd : δ ∈ Ioc 0 (R+r)) :
    let D := R+r
    let u := (D-δ)/D
    closedBall ((R*u : ℝ) : ℂ) (min R r * (δ/D)) ⊆
      closedBall ((D-δ : ℝ) : ℂ) r ∩ closedBall 0 R := by
  dsimp only
  let u := (R+r-δ)/(R+r)
  let d := δ/(R+r)
  have hD : 0 < R+r := by positivity
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hd.2) hD.le
  have hd0 : 0 ≤ d := div_nonneg hd.1.le hD.le
  have hsum : u+d=1 := by dsimp [u,d]; field_simp; ring
  have hsep : R+r-δ = (R+r)*u := by dsimp [u]; field_simp
  have hsmallR := mul_le_mul_of_nonneg_right (min_le_left R r) hd0
  have hsmallr := mul_le_mul_of_nonneg_right (min_le_right R r) hd0
  apply subset_inter
  · apply closedBall_subset_closedBall'
    rw [Complex.isometry_ofReal.dist_eq,Real.dist_eq]
    change min R r*d+|R*u-(R+r-δ)| ≤ r
    rw [hsep,show R*u-(R+r)*u = -(r*u) by ring,abs_neg,abs_of_nonneg (mul_nonneg hr.le hu)]
    nlinarith [congrArg (fun x => r*x) hsum]
  · apply closedBall_subset_closedBall'
    rw [dist_zero_right,Complex.norm_real,Real.norm_eq_abs]
    change min R r*d+|R*u| ≤ R
    rw [abs_of_nonneg (mul_nonneg hR.le hu)]
    nlinarith [congrArg (fun x => R*x) hsum]

theorem quadratic_lower {R r : ℝ} (hR : 0 < R) (hr : 0 < r) {δ : ℝ} (hd : δ ∈ Ioc 0 (R+r)) :
    (min R r / (R*(R+r)))^2 * δ^2 ≤ fraction R r δ := by
  have hv := measure_mono (μ := (volume : Measure ℂ)) (inscribed hR hr hd)
  have hfin : volume (closedBall (((R+r-δ):ℝ):ℂ) r ∩ closedBall (0:ℂ) R) ≠ ∞ :=
    ((measure_mono inter_subset_right).trans_lt (measure_closedBall_lt_top : volume (closedBall (0:ℂ) R) < ∞)).ne
  have hvol := ENNReal.toReal_mono hfin hv
  rw [circle_area _ (mul_nonneg (le_min hR.le hr.le) (div_nonneg hd.1.le (by positivity)))] at hvol
  rw [fraction,CoverageLaw.overlap,ENNReal.toReal_div,circle_area 0 hR.le]
  apply (le_div_iff₀ (by positivity)).mpr
  refine le_trans (le_of_eq ?_) hvol
  field_simp

theorem global_lower {R r b : ℝ} (hR : 0 < R) (hr : 0 < r) (hb : 0 < b)
    (ht : Tendsto (fun δ => fraction R r δ / δ^(3/2:ℝ)) (𝓝[>] 0) (𝓝 b)) :
    ∃ c > 0, ∀ δ ∈ Ioc 0 (R+r), c * δ^(3/2:ℝ) ≤ fraction R r δ := by
  have hhalf : (b/2) < b := by linarith
  obtain ⟨ε, he, hnear⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp (ht.eventually_const_lt hhalf)
  let k := (min R r / (R*(R+r)))^2
  have hk : 0 < k := by dsimp [k]; positivity
  let c' := k*ε^2 / (R+r)^(3/2:ℝ)
  have hc : 0 < c' := by dsimp [c']; positivity
  refine ⟨min (b/2) c', lt_min (by positivity) hc, ?_⟩
  intro δ hd
  have hp : 0 < δ^(3/2:ℝ) := Real.rpow_pos_of_pos hd.1 _
  by_cases h : δ < ε
  · have h' := (lt_div_iff₀ hp).mp (hnear (show δ ∈ Ioo 0 ε from ⟨hd.1,h⟩))
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hp.le).trans h'.le
  · have heδ : ε ≤ δ := le_of_not_gt h
    have hδD : δ^(3/2:ℝ) ≤ (R+r)^(3/2:ℝ) := Real.rpow_le_rpow hd.1.le hd.2 (by norm_num)
    calc
      _ ≤ c'*(R+r)^(3/2:ℝ) := mul_le_mul (min_le_right _ _) hδD hp.le hc.le
      _ = k*ε^2 := div_mul_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos (by positivity) _))
      _ ≤ k*δ^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le heδ 2) hk.le
      _ ≤ _ := quadratic_lower hR hr hd

theorem jacobian (R r : ℝ) :
    Measurable (fun δ : ℝ => R+r-δ) ∧
    (∀ δ ∈ Ioc 0 (R+r), |R+r-δ| ≤ R+r) ∧
    Tendsto (fun δ : ℝ => R+r-δ) (𝓝[>] 0) (𝓝 (R+r)) := by
  refine ⟨measurable_const.sub measurable_id, ?_, ?_⟩
  · intro δ hd; rw [abs_of_nonneg (sub_nonneg.mpr hd.2)]
    exact sub_le_self _ hd.1.le
  · have h : Tendsto (fun δ : ℝ => R+r-δ) (𝓝[>] 0) (𝓝 (R+r-(0:ℝ))) :=
      (continuous_const.sub continuous_id : Continuous (fun δ : ℝ => R+r-δ)).continuousWithinAt
    simpa only [sub_zero] using h

theorem layer_limit {R r b : ℝ} (hR : 0 < R) (hr : 0 < r) (hb : 0 < b)
    (ht : Tendsto (fun δ => fraction R r δ / δ^(3/2:ℝ)) (𝓝[>] 0) (𝓝 b)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ δ in Ioc 0 (R+r), (R+r-δ) * (1-fraction R r δ)^n)
      atTop (𝓝 ((R+r) * (b^(-(2/3):ℝ) * Real.Gamma (5/3)))) := by
  obtain ⟨c,hc,hl⟩ := global_lower hR hr hb ht
  obtain ⟨mJ,hJ,hJ₀⟩ := jacobian R r
  have h := CoverageAsymptotic.boundary_slice (a := (3/2:ℝ)) (b := some b) (by norm_num)
    (show 0 < R+r by linarith) hc (show 0 ≤ R+r by linarith)
    (measurable_fraction hR r) mJ (fun δ _ => fraction_le_one hR r δ)
    hl hJ ⟨hb,ht⟩ hJ₀
  norm_num [CoverageAsymptotic.coefficient] at h ⊢
  exact h

end CoverageCircleBound

namespace CoverageAnswer
open MeasureTheory Filter Metric Real Set
open scoped Topology ENNReal



theorem circle {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      (π*(R+r)^2-(CoverageLaw.expected (CoverageLaw.centerLaw (closedBall 0 R)) n r).toReal))
      atTop (𝓝 (circleCoefficient R r)) := by
  let B := (4*Real.sqrt 2/3)*Real.sqrt (R*r/(R+r))
  let A := π*R^2
  have hb : 0 < B := by dsimp [B]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have ratio (δ : ℝ) : CoverageCircleBound.fraction R r δ =
      CoverageCircle.overlap R r δ / A := by
    unfold CoverageCircleBound.fraction CoverageLaw.overlap
    rw [ENNReal.toReal_div]
    change volume.real (_ ∩ _) / volume.real (closedBall (0:ℂ) R) = _
    rw [inter_comm,CoverageCircle.complex_overlap hR.le hr.le,CoveragePlane.disk_volume_real hR.le]
    simp [A]
  have ht : Tendsto (fun δ => CoverageCircleBound.fraction R r δ / δ^(3/2:ℝ))
      (𝓝[>] 0) (𝓝 (B/A)) := by
    apply ((CoverageCircle.tangent_limit hR hr).div_const A).congr
    intro δ
    rw [ratio,div_right_comm]
  have h := (CoverageCircleBound.layer_limit hR hr (div_pos hb hA) ht).const_mul (2*π)
  convert h using 1
  · funext n
    rw [CoveragePlane.circle_deficit hR hr]
    simp only [CoverageCircleBound.fraction]
    exact mul_left_comm _ _ _
  · unfold circleCoefficient
    dsimp [A,B]
    ring

end CoverageAnswer

open Set MeasureTheory Filter Metric
open scoped ENNReal Topology
namespace CoveragePolygon

def triangle (b c h : ℝ) : Set ℂ := {z | 0 ≤ z.re ∧ 0 ≤ z.im ∧ b*z.re+c*z.im ≤ h}

private def cartTriangle (b c h : ℝ) : Set (ℝ×ℝ) :=
  {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ b*z.1+c*z.2 ≤ h}

private theorem cart_meas (b c h : ℝ) : MeasurableSet (cartTriangle b c h) := by
  apply (measurableSet_le measurable_const measurable_fst).inter
  apply (measurableSet_le measurable_const measurable_snd).inter
  exact measurableSet_le ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)) measurable_const

theorem triangle_volume {b c h : ℝ} (hb : 0<b) (hc : 0<c) (hh : 0≤h) :
    volume (triangle b c h) = ENNReal.ofReal (h^2/(2*b*c)) := by
  classical
  let L := h/b
  let f := fun x : ℝ => (h-b*x)/c
  have hL : 0 ≤ L := div_nonneg hh hb.le
  have hSlice (x : ℝ) : Prod.mk x ⁻¹' cartTriangle b c h =
      if x ∈ Icc 0 L then Icc 0 (f x) else ∅ := by
    by_cases hx : x ∈ Icc 0 L
    · rw [if_pos hx]; ext y
      change (0≤x ∧ 0≤y ∧ b*x+c*y≤h) ↔ (0≤y ∧ y≤(h-b*x)/c)
      rw [le_div_iff₀ hc]; constructor
      · rintro ⟨_,hy,hq⟩; exact ⟨hy,by linarith⟩
      · rintro ⟨hy,hq⟩; exact ⟨hx.1,hy,by linarith⟩
    · rw [if_neg hx]; apply Set.eq_empty_iff_forall_notMem.mpr
      rintro y ⟨hx0,hy,hq⟩
      apply hx
      exact ⟨hx0,(le_div_iff₀ hb).mpr (by nlinarith [mul_nonneg hc.le hy])⟩
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hpos : 0 ≤ᵐ[volume.restrict (Icc 0 L)] f := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with x hx
    exact div_nonneg (by have := (le_div_iff₀ hb).mp hx.2; linarith) hc.le
  change volume (Complex.measurableEquivRealProd ⁻¹' cartTriangle b c h) = _
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage (cart_meas b c h).nullMeasurableSet]
  change volume.prod volume (cartTriangle b c h) = _
  rw [Measure.prod_apply (cart_meas b c h)]
  have hi (x : ℝ) : volume (Prod.mk x ⁻¹' cartTriangle b c h) =
      (Icc 0 L).indicator (fun x => ENNReal.ofReal (f x)) x := by
    rw [hSlice]; split_ifs with hx <;> simp [hx,Real.volume_Icc]
  simp_rw [hi]
  rw [lintegral_indicator measurableSet_Icc,←ofReal_integral_eq_lintegral_ofReal
      (hf.continuousOn.integrableOn_compact isCompact_Icc) hpos,
    integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hL]
  congr 1
  change (∫ x in (0:ℝ)..L, (h-b*x)/c) = _
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub
    (intervalIntegrable_const) (show IntervalIntegrable (fun x : ℝ => b*x) volume 0 L from (by fun_prop : Continuous (fun x : ℝ => b*x)).intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id]
  dsimp [L]
  simp only [sub_zero]
  field_simp
  ring

noncomputable def chart (e f : ℂ) : ℂ →ₗ[ℝ] ℂ :=
  Complex.reCLM.toLinearMap.smulRight e + Complex.imCLM.toLinearMap.smulRight f

theorem chart_apply (e f z : ℂ) : chart e f z = z.re • e + z.im • f := rfl

theorem chart_det (e f : ℂ) : LinearMap.det (chart e f) = e.re*f.im-f.re*e.im := by
  rw [←LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,chart_apply]

def cone : Set ℂ := {z | 0 ≤ z.re ∧ 0 ≤ z.im}
def dot (u z : ℂ) : ℝ := u.re*z.re+u.im*z.im

private theorem chart_norm (e f z : ℂ) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hz : z ∈ cone) :
    ‖chart e f z‖ ≤ z.re+z.im := by
  rw [chart_apply]
  simpa [norm_smul,he,hf,Real.norm_eq_abs,abs_of_nonneg hz.1,abs_of_nonneg hz.2] using
    norm_add_le (z.re • e) (z.im • f)

private theorem disk_test (u e f z : ℂ) {b c r δ : ℝ}
    (hu : ‖u‖=1) (hb : b= -dot u e) (hc : c= -dot u f) (hr : 0≤r) :
    chart e f z ∈ closedBall ((r-δ) • u) r ↔
      ‖chart e f z‖^2 + 2*(r-δ)*(b*z.re+c*z.im) ≤ δ*(2*r-δ) := by
  have unitSq : u.re*u.re+u.im*u.im=1 := by
    have h := Complex.sq_norm u
    rw [hu] at h
    change 1^2 = u.re*u.re+u.im*u.im at h
    linarith
  have hdiff : ‖chart e f z - (r-δ) • u‖^2 =
      ‖chart e f z‖^2 + 2*(r-δ)*(b*z.re+c*z.im) + (r-δ)^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      chart_apply,Complex.add_re,Complex.add_im,hb,hc,dot]
    linear_combination (r-δ)^2 * unitSq
  rw [Metric.mem_closedBall,dist_eq_norm,←sq_le_sq₀ (norm_nonneg _) hr,hdiff]
  constructor <;> intro h <;> nlinarith only [h]

private theorem coord_bound {z : ℂ} {b c h : ℝ} (hb : 0<b) (hc : 0<c)
    (hz : z ∈ triangle b c h) : z.re + z.im ≤ (1/b+1/c)*h := by
  obtain ⟨hx,hy,hv⟩ := hz
  have hx' : z.re ≤ h/b := (le_div_iff₀ hb).mpr (by nlinarith only [hv,mul_nonneg hc.le hy])
  have hy' : z.im ≤ h/c := (le_div_iff₀ hc).mpr (by nlinarith only [hv,mul_nonneg hb.le hx])
  calc
    _ ≤ h/b + h/c := add_le_add hx' hy'
    _ = _ := by ring

private theorem tri_measure {e f : ℂ} {b c h : ℝ} (hb : 0<b) (hc : 0<c) (hh : 0≤h) :
    volume (chart e f '' triangle b c h) =
      ENNReal.ofReal (|e.re*f.im-f.re*e.im| * h^2/(2*b*c)) := by
  rw [Measure.addHaar_image_linearMap,chart_det,triangle_volume hb hc hh,
    ←ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  ring

private theorem inclusions {S : Set ℂ} {e f u : ℂ} {b c r L δ : ℝ}
    (he : ‖e‖=1) (hf : ‖f‖=1) (hu : ‖u‖=1) (hb : 0<b) (hc : 0<c)
    (hbe : b= -dot u e) (hcf : c= -dot u f) (hr : 0<r)
    (houter : S ⊆ chart e f '' cone)
    (hinner : ∀ z ∈ cone, z.re+z.im≤L → chart e f z ∈ S)
    (C K : ℝ) (hC : C = 1/b+1/c) (hK : r*K=C^2+1)
    (hδ : 0 < δ) (hδr : 2*δ≤r) (hlocal : C*δ≤L) :
    chart e f '' triangle b c (δ*(1-K*δ)) ⊆ closedBall ((r-δ) • u) r ∩ S ∧
    closedBall ((r-δ) • u) r ∩ S ⊆ chart e f '' triangle b c (δ*(1+δ/r)) := by
  have hCpos : 0<C := by rw [hC]; positivity
  have hKpos : 0<K := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hr.le h, sq_nonneg C]
  have hrd : 0 < r-δ := by linarith
  constructor
  · rintro y ⟨z,hz,rfl⟩
    have hco : z ∈ cone := ⟨hz.1,hz.2.1⟩
    have hq := hz.2.2
    have hl : δ*(1-K*δ) ≤ δ := by nlinarith only [mul_nonneg hKpos.le (sq_nonneg δ)]
    have hxy : z.re+z.im ≤ C*δ :=
      (coord_bound hb hc hz).trans (by rw [←hC]; exact mul_le_mul_of_nonneg_left hl hCpos.le)
    have hnorm := (chart_norm e f z he hf hco).trans hxy
    have hnorm2 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hCpos.le hδ.le)).mpr hnorm
    refine ⟨(disk_test u e f z hu hbe hcf hr.le).mpr ?_, hinner z hco (hxy.trans hlocal)⟩
    have hq0 : 0≤b*z.re+c*z.im := add_nonneg (mul_nonneg hb.le hco.1) (mul_nonneg hc.le hco.2)
    have h1 : 2*(r-δ)*(b*z.re+c*z.im)≤2*r*(δ*(1-K*δ)) :=
      (mul_le_mul_of_nonneg_right (by linarith : 2*(r-δ)≤2*r) hq0).trans
        (mul_le_mul_of_nonneg_left hq (by positivity))
    have h2 : (C*δ)^2+2*r*(δ*(1-K*δ)) = δ*(2*r-δ)-(C*δ)^2-δ^2 := by
      linear_combination -2*δ^2*hK
    nlinarith only [hnorm2,h1,h2,sq_nonneg (C*δ),sq_nonneg δ]
  · rintro y ⟨hy,hyS⟩
    obtain ⟨z,hco,rfl⟩ := houter hyS
    refine ⟨z,⟨hco.1,hco.2,?_⟩,rfl⟩
    have htest := (disk_test u e f z hu hbe hcf hr.le).mp hy
    have h1 : 2*(r-δ)*(b*z.re+c*z.im) ≤ δ*(2*r-δ) := by nlinarith only [htest,sq_nonneg ‖chart e f z‖]
    have h2 : δ*(2*r-δ) ≤ 2*(r-δ)*(δ*(1+δ/r)) := by
      apply sub_nonneg.mp
      calc
        0 ≤ δ^2*(r-2*δ)/r := by positivity [show 0≤r-2*δ by linarith]
        _ = _ := by field_simp; ring
    exact le_of_mul_le_mul_left (h1.trans h2) (by positivity : 0<2*(r-δ))

theorem corner_area {S : Set ℂ} {e f u : ℂ} {b c r L : ℝ}
    (he : ‖e‖=1) (hf : ‖f‖=1) (hu : ‖u‖=1)
    (hb : 0<b) (hc : 0<c) (hbe : b= -dot u e) (hcf : c= -dot u f) (hr : 0<r) (hL : 0<L)
    (houter : S ⊆ chart e f '' cone)
    (hinner : ∀ z ∈ cone, z.re+z.im≤L → chart e f z ∈ S) :
    Tendsto (fun δ : ℝ => volume.real (closedBall ((r-δ) • u) r ∩ S)/δ^2)
      (𝓝[>] 0) (𝓝 (|e.re*f.im-f.re*e.im|/(2*b*c))) := by
  let C := 1/b+1/c
  let K := (C^2+1)/r
  let A := |e.re*f.im-f.re*e.im|/(2*b*c)
  have hC : 0<C := by dsimp [C]; positivity
  have hK : 0<K := by dsimp [K]; positivity
  have hrK : r*K=C^2+1 := by dsimp [K]; field_simp
  have hlow : ContinuousAt (fun t : ℝ => A*(1-K*t)^2) 0 := by fun_prop
  have hupp : ContinuousAt (fun t : ℝ => A*(1+t/r)^2) 0 := by fun_prop
  have hlo : Tendsto (fun t : ℝ => A*(1-K*t)^2) (𝓝[>] 0) (𝓝 A) := by
    simpa using (hlow.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
  have hhi : Tendsto (fun t : ℝ => A*(1+t/r)^2) (𝓝[>] 0) (𝓝 A) := by
    simpa using (hupp.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
  have ht (a:ℝ) (ha:0<a) : ∀ᶠ t : ℝ in 𝓝[>] 0, t<a :=
    (show ∀ᶠ t : ℝ in 𝓝 0, t<a from Iio_mem_nhds ha).filter_mono nhdsWithin_le_nhds
  have hevent : ∀ᶠ t : ℝ in 𝓝[>] 0,
      A*(1-K*t)^2 ≤ volume.real (closedBall ((r-t) • u) r ∩ S)/t^2 ∧
      volume.real (closedBall ((r-t) • u) r ∩ S)/t^2 ≤ A*(1+t/r)^2 := by
    filter_upwards [self_mem_nhdsWithin, ht (r/2) (by positivity), ht (1/K) (by positivity),
      ht (L/C) (by positivity)] with t (ht0 : 0<t) htr htK htC
    have htK' : K*t ≤ 1 := by linarith [(lt_div_iff₀ hK).mp htK]
    have htC' : C*t ≤ L := by linarith [(lt_div_iff₀ hC).mp htC]
    have hs := inclusions he hf hu hb hc hbe hcf hr houter hinner C K rfl hrK ht0 (by linarith) htC'
    have htl : 0 ≤ t*(1-K*t) := mul_nonneg ht0.le (by linarith)
    have htu : 0 ≤ t*(1+t/r) := by positivity
    have finite : volume (chart e f '' triangle b c (t*(1+t/r))) ≠ ⊤ := by rw [tri_measure hb hc htu]; simp
    have ml := measureReal_mono hs.1 (ne_top_of_le_ne_top finite (measure_mono hs.2))
    have mu := measureReal_mono hs.2 finite
    have val (v : ℝ) (hv : 0≤t*v) :
        volume.real (chart e f '' triangle b c (t*v))/t^2 = A*v^2 := by
      rw [measureReal_def, tri_measure hb hc hv, ENNReal.toReal_ofReal (by positivity)]
      dsimp [A]
      field_simp [ht0.ne', hb.ne', hc.ne']
    constructor
    · rw [←val _ htl]; exact div_le_div_of_nonneg_right ml (sq_nonneg _)
    · rw [←val _ htu]; exact div_le_div_of_nonneg_right mu (sq_nonneg _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi (hevent.mono fun _ h => h.1)
    (hevent.mono fun _ h => h.2)

theorem vertex_area {S : Set ℂ} {v e f u : ℂ} {b c r L : ℝ}
    (he : ‖e‖=1) (hf : ‖f‖=1) (hu : ‖u‖=1)
    (hb : 0<b) (hc : 0<c) (hbe : b= -dot u e) (hcf : c= -dot u f) (hr : 0<r) (hL : 0<L)
    (houter : ∀ y ∈ S, ∃ z ∈ cone, y=v+chart e f z)
    (hinner : ∀ z ∈ cone, z.re+z.im≤L → v+chart e f z ∈ S) :
    Tendsto (fun δ : ℝ => volume.real (closedBall (v+(r-δ) • u) r ∩ S)/δ^2)
      (𝓝[>] 0) (𝓝 (|e.re*f.im-f.re*e.im|/(2*b*c))) := by
  let S' := (fun y => v+y) ⁻¹' S
  have ho : S' ⊆ chart e f '' cone := by
    intro y hy
    obtain ⟨z,hz,heq⟩ := houter (v+y) hy
    exact ⟨z,hz,(add_left_cancel heq).symm⟩
  have h := corner_area he hf hu hb hc hbe hcf hr hL ho hinner
  have eqv (δ:ℝ) : volume.real (closedBall ((r-δ) • u) r ∩ S') =
      volume.real (closedBall (v+(r-δ) • u) r ∩ S) := by
    have heq : closedBall ((r-δ) • u) r ∩ S' =
        (fun y => v+y) ⁻¹' (closedBall (v+(r-δ) • u) r ∩ S) := by
      ext y; change (dist y _ ≤ r ∧ v+y ∈ S) ↔ (dist (v+y) (v+_) ≤ r ∧ v+y ∈ S)
      simp [dist_eq_norm]
    rw [measureReal_def,measureReal_def,heq,measure_preimage_add]
  simpa only [eqv] using h

theorem vertex_area_of_convex {S : Set ℂ} {v e f u : ℂ} {b c r L : ℝ}
    (he : ‖e‖=1) (hf : ‖f‖=1) (hu : ‖u‖=1)
    (hb : 0<b) (hc : 0<c) (hbe : b= -dot u e) (hcf : c= -dot u f) (hr : 0<r) (hL : 0<L)
    (houter : ∀ y ∈ S, ∃ z ∈ cone, y=v+chart e f z)
    (hconv : Convex ℝ S) (hv : v ∈ S) (hev : v+L • e ∈ S) (hfv : v+L • f ∈ S) :
    Tendsto (fun δ : ℝ => volume.real (closedBall (v+(r-δ) • u) r ∩ S)/δ^2)
      (𝓝[>] 0) (𝓝 (|e.re*f.im-f.re*e.im|/(2*b*c))) := by
  apply vertex_area he hf hu hb hc hbe hcf hr hL houter
  intro z hz hsum
  let w : Fin 3 → ℝ := ![1-(z.re+z.im)/L,z.re/L,z.im/L]
  let q : Fin 3 → ℂ := ![v,v+L • e,v+L • f]
  have hpos (i : Fin 3) (_ : i ∈ (Finset.univ : Finset (Fin 3))) : 0≤w i := by
    fin_cases i
    · exact sub_nonneg.mpr ((div_le_one hL).mpr hsum)
    · exact div_nonneg hz.1 hL.le
    · exact div_nonneg hz.2 hL.le
  have hone : ∑ i, w i = 1 := by simp [w, Fin.sum_univ_succ]; ring
  have hq (i : Fin 3) (_ : i ∈ (Finset.univ : Finset (Fin 3))) : q i ∈ S := by
    fin_cases i <;> first | exact hv | exact hev | exact hfv
  convert hconv.sum_mem hpos hone hq using 1
  apply Complex.ext <;> simp [w,q,Fin.sum_univ_succ,chart_apply,Complex.real_smul,Complex.mul_re,Complex.mul_im] <;> field_simp <;> ring



theorem square_vertex_area {s r : ℝ} (hs : 0<s) (hr : 0<r) {u : ℂ}
    (hu : ‖u‖=1) (hx : u.re<0) (hy : u.im<0) :
    Tendsto (fun δ : ℝ => volume.real (closedBall ((r-δ) • u) r ∩ square s)/δ^2)
      (𝓝[>] 0) (𝓝 (1/(2*u.re*u.im))) := by
  have hchart (z : ℂ) : chart 1 Complex.I z = z := by
    apply Complex.ext <;> simp [chart_apply,Complex.real_smul]
  have houter : square s ⊆ chart 1 Complex.I '' cone := by
    intro z hz
    exact ⟨z,⟨hz.1.1,hz.2.1⟩,hchart _⟩
  have hinner (z : ℂ) (hz : z ∈ cone) (h : z.re+z.im ≤ s) : chart 1 Complex.I z ∈ square s := by
    rw [hchart]
    exact ⟨⟨hz.1,by linarith [hz.2]⟩,⟨hz.2,by linarith [hz.1]⟩⟩
  simpa [dot] using (corner_area (e:=(1:ℂ)) (f:=Complex.I) (u:=u) (b:= -u.re) (c:= -u.im)
    (by simp) (by simp) hu (by linarith) (by linarith) (by simp [dot]) (by simp [dot])
    hr hs houter hinner)

end CoveragePolygon

namespace CoverageEdge

open Real Set MeasureTheory Filter Metric
open scoped Topology Interval ENNReal
noncomputable section

def halfPlane : Set ℂ := {z | z.re ≤ 0}
def rectangle (a h : ℝ) : Set ℂ := {z | -a ≤ z.re ∧ z.re ≤ 0 ∧ |z.im| ≤ h}

private theorem ball_sq {r : ℝ} (hr : 0≤r) (d : ℝ) (z : ℂ) :
    z ∈ closedBall (d:ℂ) r ↔ (z.re-d)^2 + z.im^2 ≤ r^2 := by
  rw [mem_closedBall,dist_eq_norm,Complex.norm_eq_sqrt_sq_add_sq,Real.sqrt_le_iff]
  simp [hr]

private theorem sqrt_abs (y c : ℝ) : |y| < sqrt c ↔ y^2 < c := by
  rw [← Real.sqrt_sq_eq_abs y]
  exact sqrt_lt_sqrt_iff (sq_nonneg y)

theorem half_area {r δ : ℝ} (hr : 0<r) (hδ : 0≤δ) :
    volume.real (closedBall ((r-δ:ℝ):ℂ) r ∩ halfPlane) = CoverageCircle.cap r δ := by
  let d := r-δ
  let H := fun x : ℝ => sqrt (r^2-(x-d)^2)
  have hc : Continuous H := by dsimp [H]; fun_prop
  have ho : (closedBall (d:ℂ) r ∩ halfPlane : Set ℂ) =ᵐ[volume] (ball (d:ℂ) r ∩ halfPlane : Set ℂ) := by
    filter_upwards [compl_mem_ae_iff.mpr (Measure.addHaar_sphere volume (d:ℂ) r)] with z hz
    change ¬ dist z (d:ℂ)=r at hz
    exact propext (and_congr ((le_iff_lt_or_eq).trans (or_iff_left hz)) Iff.rfl)
  let s := regionBetween (-H) H (Icc (-δ) 0)
  have hm : MeasurableSet s := measurableSet_regionBetween hc.neg.measurable hc.measurable measurableSet_Icc
  have he : ball (d:ℂ) r ∩ halfPlane = Complex.measurableEquivRealProd ⁻¹' s := by
    ext z
    change (dist z (d:ℂ)<r ∧ z.re≤0) ↔ (-δ≤z.re ∧ z.re≤0) ∧ -H z.re<z.im ∧ z.im<H z.re
    rw [← abs_lt,dist_eq_norm,Complex.norm_eq_sqrt_sq_add_sq,Real.sqrt_lt' hr]
    simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero,H,sqrt_abs]
    constructor
    · rintro ⟨h1,h2⟩
      dsimp [d] at h1 ⊢
      exact ⟨⟨by nlinarith [sq_nonneg z.im, sq_nonneg (z.re+δ)],h2⟩,by linarith⟩
    · rintro ⟨⟨_,hx⟩,h⟩
      exact ⟨by linarith,hx⟩
  rw [measureReal_def,measure_congr ho,he,Complex.volume_preserving_equiv_real_prod.measure_preimage hm.nullMeasurableSet,
    Measure.volume_eq_prod]
  change ((volume.prod volume) (regionBetween (-H) H (Icc (-δ) 0))).toReal = _
  rw [volume_regionBetween_eq_integral (μ := (volume : Measure ℝ)) (s := Icc (-δ) 0)
    hc.neg.integrableOn_Icc hc.integrableOn_Icc measurableSet_Icc (fun x _ => neg_le_self (sqrt_nonneg _))]
  have hh : H-(-H) = fun x => 2*H x := by ext x; simp; ring
  rw [hh,ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc (fun _ _ => mul_nonneg (by norm_num) (sqrt_nonneg _))),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  calc
    _ = ∫ x in (-δ)..0, (fun t : ℝ => 2*sqrt (t*(2*r-t))) (x+δ) := by
      apply intervalIntegral.integral_congr
      intro x _
      change 2*sqrt (r^2-(x-(r-δ))^2) = 2*sqrt ((x+δ)*(2*r-(x+δ)))
      congr 2
      ring
    _ = _ := by
      rw [intervalIntegral.integral_comp_add_right (fun t : ℝ => 2*sqrt (t*(2*r-t))) δ,neg_add_cancel,zero_add]
      rfl

/-- Shallow disk caps are contained in any fixed rectangle adjoining the supporting line. -/
theorem rect_contains_cap {r a h δ : ℝ} (hr : 0<r) (hh : 0<h) (ha : δ≤a)
    (hd : δ≤r) (hw : δ≤h^2/(2*r)) :
    closedBall ((r-δ:ℝ):ℂ) r ∩ halfPlane ⊆ rectangle a h := by
  intro z hz
  have hx : z.re ≤ 0 := hz.2
  have hb := (ball_sq hr.le (r-δ) z).mp hz.1
  have hleft : -δ ≤ z.re := by nlinarith [sq_nonneg z.im, sq_nonneg (z.re+δ)]
  have hy : z.im^2 ≤ 2*r*δ := by
    nlinarith only [hb, mul_nonpos_of_nonpos_of_nonneg hx (sub_nonneg.mpr hd),sq_nonneg z.re,sq_nonneg δ]
  have hw' := (le_div_iff₀ (by linarith : 0<2*r)).mp hw
  have ht : z.im^2 ≤ h^2 := by nlinarith only [hy,hw']
  exact ⟨by linarith,hx,by simpa only [← Real.sqrt_sq_eq_abs z.im,Real.sqrt_sq hh.le] using Real.sqrt_le_sqrt ht⟩

theorem edge_exact {S : Set ℂ} {r a h : ℝ} (hr : 0<r) (ha : 0<a) (hh : 0<h)
    (hout : S ⊆ halfPlane) (hin : rectangle a h ⊆ S) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, volume.real (closedBall ((r-δ:ℝ):ℂ) r ∩ S) = CoverageCircle.cap r δ := by
  have hwidth : 0 < h^2/(2*r) := by positivity
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds ha).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds hwidth).filter_mono nhdsWithin_le_nhds] with δ (hδ : 0<δ) h1 h2 h3
  have eq : closedBall ((r-δ:ℝ):ℂ) r ∩ S = closedBall ((r-δ:ℝ):ℂ) r ∩ halfPlane :=
    Subset.antisymm (inter_subset_inter_right _ hout)
      (fun _ hz => ⟨hz.1,hin (rect_contains_cap hr hh h1.le h2.le h3.le hz)⟩)
  rw [eq,half_area hr hδ.le]

theorem edge_limit {S : Set ℂ} {r a h : ℝ} (hr : 0<r) (ha : 0<a) (hh : 0<h)
    (hout : S ⊆ halfPlane) (hin : rectangle a h ⊆ S) :
    Tendsto (fun δ : ℝ => volume.real (closedBall ((r-δ:ℝ):ℂ) r ∩ S)/δ^(3/2:ℝ)) (𝓝[>] 0)
      (𝓝 ((4/3)*sqrt (2*r))) := by
  apply (CoverageCircle.cap_limit r).congr'
  filter_upwards [edge_exact hr ha hh hout hin] with δ he
  rw [he]

/-- The same cap at an arbitrary point and outward unit normal in the complex plane. -/
theorem oriented_exact {S : Set ℂ} {v u : ℂ} {r a h : ℝ} (hu : ‖u‖=1)
    (hr : 0<r) (ha : 0<a) (hh : 0<h)
    (hout : ∀ z : ℂ, v+u*z ∈ S → z.re ≤ 0)
    (hin : ∀ z ∈ rectangle a h, v+u*z ∈ S) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, volume.real (closedBall (v+(r-δ) • u) r ∩ S) = CoverageCircle.cap r δ := by
  let q : Circle := ⟨u,mem_sphere_zero_iff_norm.mpr hu⟩
  let T := _root_.rotation q
  let e := T.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.addLeft v)
  have hm : MeasurePreserving e volume volume := (measurePreserving_add_left volume v).comp T.measurePreserving
  have he (z : ℂ) : e z = v+u*z := rfl
  have ho : e ⁻¹' S ⊆ halfPlane := fun z hz => hout z hz
  have hi : rectangle a h ⊆ e ⁻¹' S := fun z hz => hin z hz
  filter_upwards [edge_exact hr ha hh ho hi] with δ hδ
  have heq : e ⁻¹' (closedBall (v+(r-δ) • u) r ∩ S) =
      closedBall ((r-δ:ℝ):ℂ) r ∩ (e ⁻¹' S) := by
    ext z
    change (dist (e z) (v+(r-δ) • u) ≤ r ∧ e z ∈ S) ↔ (dist z ((r-δ:ℝ):ℂ) ≤ r ∧ e z ∈ S)
    rw [he,dist_eq_norm,dist_eq_norm,Complex.real_smul,
      show v+u*z-(v+((r-δ:ℝ):ℂ)*u) = u*(z-((r-δ:ℝ):ℂ)) by ring,norm_mul,hu,one_mul]
  have hv := hm.measure_preimage_equiv (closedBall (v+(r-δ) • u) r ∩ S)
  rw [heq] at hv
  simpa only [measureReal_def,hv] using hδ

theorem oriented_limit {S : Set ℂ} {v u : ℂ} {r a h : ℝ} (hu : ‖u‖=1)
    (hr : 0<r) (ha : 0<a) (hh : 0<h)
    (hout : ∀ z : ℂ, v+u*z ∈ S → z.re ≤ 0)
    (hin : ∀ z ∈ rectangle a h, v+u*z ∈ S) :
    Tendsto (fun δ : ℝ => volume.real (closedBall (v+(r-δ) • u) r ∩ S)/δ^(3/2:ℝ)) (𝓝[>] 0)
      (𝓝 ((4/3)*sqrt (2*r))) := by
  apply (CoverageCircle.cap_limit r).congr'
  filter_upwards [oriented_exact hu hr ha hh hout hin] with δ he
  rw [he]

theorem oriented_div_sq {S : Set ℂ} {v u : ℂ} {r a h : ℝ} (hu : ‖u‖=1)
    (hr : 0<r) (ha : 0<a) (hh : 0<h)
    (hout : ∀ z : ℂ, v+u*z ∈ S → z.re ≤ 0)
    (hin : ∀ z ∈ rectangle a h, v+u*z ∈ S) :
    Tendsto (fun δ : ℝ => volume.real (closedBall (v+(r-δ) • u) r ∩ S)/δ^2) (𝓝[>] 0) atTop := by
  have hl := oriented_limit hu hr ha hh hout hin
  have hg := hl.pos_mul_atTop (by positivity) (tendsto_rpow_neg_nhdsGT_zero (by norm_num : -(1/2:ℝ)<0))
  apply hg.congr'
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0<δ)
  let A := volume.real (closedBall (v+(r-δ) • u) r ∩ S)
  change A/δ^(3/2:ℝ)*δ^(-(1/2):ℝ) = A/δ^2
  calc
    _ = A*(δ^(-(1/2):ℝ)/δ^(3/2:ℝ)) := by ring
    _ = A*δ^(-(1/2)-(3/2):ℝ) := by rw [rpow_sub hδ]
    _ = _ := by norm_num [Real.rpow_neg hδ.le,div_eq_mul_inv]


end
end CoverageEdge

namespace CoverageConvex
open Set MeasureTheory MeasureTheory.Measure AffineMap Real Filter Metric
open scoped ENNReal Topology

theorem homothety_subset {S : Set ℂ} (hS : Convex ℝ S) {x z : ℂ} (hz : z ∈ S)
    {r D t : ℝ} (hd : ∀ y ∈ S, dist z y ≤ D)
    (ht : t ∈ Icc 0 1) (hfit : t*D + dist x z ≤ r) :
    homothety z t '' S ⊆ closedBall x r ∩ S := by
  rintro _ ⟨y,hy,rfl⟩
  constructor
  · change dist (homothety z t y) x ≤ r
    calc
      _ ≤ dist (homothety z t y) z + dist z x := dist_triangle ..
      _ ≤ t*D + dist x z := by
        rw [dist_homothety_center,Real.norm_eq_abs,abs_of_nonneg ht.1,dist_comm z x]
        exact add_le_add (mul_le_mul_of_nonneg_left (hd y hy) ht.1) le_rfl
      _ ≤ r := hfit
  · rw [homothety_eq_lineMap]
    exact hS.segment_subset hz hy (lineMap_mem_segment ℝ _ _ ht)

theorem overlap_lower {S : Set ℂ} (hS : Convex ℝ S) (hs : volume S ≠ 0) (ht : volume S ≠ ∞)
    {x z : ℂ} (hz : z ∈ S) {r D δ : ℝ} (hD : 0 < D) (hd : ∀ y ∈ S, dist z y ≤ D)
    (hδ : δ ∈ Icc 0 D) (hx : dist x z ≤ r-δ) :
    (δ/D)^2 ≤ (CoverageLaw.overlap S r x).toReal := by
  have ht' : δ/D ∈ Icc 0 1 := ⟨div_nonneg hδ.1 hD.le,(div_le_one hD).mpr hδ.2⟩
  have hin := homothety_subset (x := x) (r := r) hS hz hd ht' (by rw [div_mul_cancel₀ _ hD.ne']; linarith)
  have hf : volume (closedBall x r ∩ S) ≠ ∞ :=
    ((measure_mono inter_subset_right).trans_lt ht.lt_top).ne
  have hv := ENNReal.toReal_mono hf (measure_mono hin)
  rw [CoverageLaw.overlap,ENNReal.toReal_div]
  apply (le_div_iff₀ (ENNReal.toReal_pos hs ht)).mpr
  simpa [addHaar_image_homothety,ENNReal.toReal_mul, abs_of_nonneg (sq_nonneg (δ/D)), ENNReal.toReal_ofReal (sq_nonneg (δ/D))] using hv

theorem uniform_lower {S : Set ℂ} (hS : Convex ℝ S) (hs : volume S ≠ 0) (ht : volume S ≠ ∞)
    {x z : ℂ} (hz : z ∈ S) {r D δ : ℝ} (hr : 0 < r) (hd : ∀ y ∈ S, dist z y ≤ D)
    (hδ : δ ∈ Icc 0 r) (hx : dist x z ≤ r-δ) :
    (1/(max D r)^2) * δ^2 ≤ (CoverageLaw.overlap S r x).toReal := by
  have hm : 0 < max D r := hr.trans_le (le_max_right ..)
  have H := overlap_lower hS hs ht hz hm (fun y hy => (hd y hy).trans (le_max_left ..))
    ⟨hδ.1,hδ.2.trans (le_max_right ..)⟩ hx
  convert H using 1
  ring

theorem fraction_le_one {S : Set ℂ} (hs : volume S ≠ 0) (ht : volume S ≠ ∞)
    (r : ℝ) (x : ℂ) : (CoverageLaw.overlap S r x).toReal ≤ 1 := by
  rw [CoverageLaw.overlap,ENNReal.toReal_div,div_le_one (ENNReal.toReal_pos hs ht)]
  exact ENNReal.toReal_mono ht (measure_mono inter_subset_right)

noncomputable def gap (D r : ℝ) := (r / max D r)^2

theorem interior_gap {S : Set ℂ} (hS : Convex ℝ S) (hs : volume S ≠ 0) (ht : volume S ≠ ∞)
    {r D : ℝ} (hr : 0 < r) (hd : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) :
    ∀ x ∈ S, gap D r ≤ (CoverageLaw.overlap S r x).toReal := by
  intro x hx
  exact overlap_lower hS hs ht hx (hr.trans_le (le_max_right D r))
    (fun y hy => (hd x hx y hy).trans (le_max_left ..)) ⟨hr.le,le_max_right ..⟩ (by simp)

theorem interior_geometric {S : Set ℂ} (hS : Convex ℝ S) (hs : volume S ≠ 0) (ht : volume S ≠ ∞)
    (hm : MeasurableSet S) {r D : ℝ} (hr : 0 < r)
    (hd : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) (n : ℕ) :
    0 ≤ ∫ x in S, (1-(CoverageLaw.overlap S r x).toReal)^n ∧
    (∫ x in S, (1-(CoverageLaw.overlap S r x).toReal)^n) ≤ volume.real S * (1-gap D r)^n := by
  have hn (x : ℂ) : 0 ≤ (1-(CoverageLaw.overlap S r x).toReal)^n :=
    pow_nonneg (sub_nonneg.mpr (fraction_le_one hs ht r x)) n
  constructor
  · exact integral_nonneg hn
  · calc
      _ ≤ ∫ _x in S, (1-gap D r)^n := by
        apply integral_mono_of_nonneg (Eventually.of_forall hn)
          (integrableOn_const (C := (1-gap D r)^n) ht)
        filter_upwards [ae_restrict_mem hm] with x hx
        exact pow_le_pow_left₀ (sub_nonneg.mpr (fraction_le_one hs ht r x)) (by linarith [interior_gap hS hs ht hr hd x hx]) n
      _ = _ := by simp [smul_eq_mul]

theorem interior_negligible {S : Set ℂ} (hS : Convex ℝ S) (hs : volume S ≠ 0) (ht : volume S ≠ ∞)
    (hm : MeasurableSet S) {r D : ℝ} (hr : 0 < r)
    (hd : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) (p : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)^p * ∫ x in S, (1-(CoverageLaw.overlap S r x).toReal)^n)
      atTop (𝓝 0) := by
  let g := gap D r
  have hg : 0 < g := by dsimp [g,gap]; exact sq_pos_of_pos (div_pos hr (hr.trans_le (le_max_right ..)))
  have hg1 : g ≤ 1 := by
    have e := (div_le_one (hr.trans_le (le_max_right D r))).mpr (le_max_right D r)
    have f := div_nonneg hr.le (hr.le.trans (le_max_right D r))
    dsimp [g,gap]; nlinarith [mul_nonneg (sub_nonneg.mpr e) (add_nonneg f zero_le_one)]
  have hpow (n : ℕ) : (1-g)^n ≤ Real.exp (-g*(n:ℝ)) := by
    rw [mul_comm,Real.exp_nat_mul]
    apply pow_le_pow_left₀ (sub_nonneg.mpr hg1)
    linarith [Real.add_one_le_exp (-g)]
  have hu := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p g hg).comp
    tendsto_natCast_atTop_atTop).const_mul (volume.real S)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ => 0)
    (h := fun n : ℕ => volume.real S * ((n:ℝ)^p*Real.exp (-g*n))) tendsto_const_nhds
    (by simpa using hu)
  · intro n
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (interior_geometric hS hs ht hm hr hd n).1
  · intro n
    have h := (interior_geometric hS hs ht hm hr hd n).2.trans
      (mul_le_mul_of_nonneg_left (hpow n) measureReal_nonneg)
    calc
      _ ≤ (n:ℝ)^p * (volume.real S * Real.exp (-g*n)) :=
        mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = _ := by ring

theorem interior_uniform {S : Set ℂ} (hS : Convex ℝ S) (hs : volume S ≠ 0) (ht : volume S ≠ ∞)
    {r D : ℝ} (hr : 0 < r) (hd : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) (p : ℝ) :
    TendstoUniformlyOn (fun (n : ℕ) (x : ℂ) => (n:ℝ)^p * (1-(CoverageLaw.overlap S r x).toReal)^n)
      (fun _ => 0) atTop S := by
  let g := gap D r
  have hg : 0 < g := sq_pos_of_pos (div_pos hr (hr.trans_le (le_max_right ..)))
  have hlim : Tendsto (fun n : ℕ => (n:ℝ)^p * Real.exp (-g*(n:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p g hg).comp tendsto_natCast_atTop_atTop
  refine Metric.tendstoUniformlyOn_iff.mpr (fun ε hε => ?_)
  filter_upwards [hlim.eventually_lt_const hε] with n hn
  intro x hx
  have hf := sub_nonneg.mpr (fraction_le_one hs ht r x)
  have hb : 1 - (CoverageLaw.overlap S r x).toReal ≤ Real.exp (-g) := by
    linarith [interior_gap hS hs ht hr hd x hx, Real.add_one_le_exp (-g)]
  have hn0 := Real.rpow_nonneg (Nat.cast_nonneg n) p
  rw [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg (mul_nonneg hn0 (pow_nonneg hf _))]
  apply lt_of_le_of_lt _ hn
  apply mul_le_mul_of_nonneg_left _ hn0
  rw [mul_comm (-g), Real.exp_nat_mul]
  exact pow_le_pow_left₀ hf hb n

end CoverageConvex

namespace CoverageSquare
open Set Metric MeasureTheory Filter Real CoveragePolygon
open scoped Topology ENNReal

theorem area {s : ℝ} (_hs : 0 ≤ s) : volume (square s) = ENNReal.ofReal s ^ 2 := by
  have he : square s = Complex.measurableEquivRealProd ⁻¹' (Icc 0 s ×ˢ Icc 0 s) := rfl
  rw [he,Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet, Measure.volume_eq_prod,Measure.prod_prod]
  simp [Real.volume_Icc,pow_two]

theorem measurable_square (s : ℝ) : MeasurableSet (square s) :=
  Complex.measurableEquivRealProd.measurable (measurableSet_Icc.prod measurableSet_Icc)

theorem convex_square (s : ℝ) : Convex ℝ (square s) := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨⟨hx1,hx2⟩,hx3,hx4⟩
  rcases hy with ⟨⟨hy1,hy2⟩,hy3,hy4⟩
  change _ ∈ Icc 0 s ∧ _ ∈ Icc 0 s
  simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul,mem_Icc]
  constructor <;> constructor
  · positivity
  · nlinarith [mul_le_mul_of_nonneg_left hx2 ha,mul_le_mul_of_nonneg_left hy2 hb,congrArg (fun u => u*s) hab]
  · positivity
  · nlinarith [mul_le_mul_of_nonneg_left hx4 ha,mul_le_mul_of_nonneg_left hy4 hb,congrArg (fun u => u*s) hab]

theorem diameter {x y : ℂ} {s : ℝ} (hx : x ∈ square s) (hy : y ∈ square s) : dist x y ≤ 2*s := by
  rcases hx with ⟨⟨hx1,hx2⟩,hx3,hx4⟩
  rcases hy with ⟨⟨hy1,hy2⟩,hy3,hy4⟩
  rw [dist_eq_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re,Complex.sub_im,two_mul]
  exact add_le_add (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by linarith,by linarith⟩)

noncomputable def fraction (s r : ℝ) (z : ℂ) : ℝ := (CoverageLaw.overlap (square s) r z).toReal

private theorem vol {s : ℝ} (hs : 0<s) : volume (square s) ≠ 0 ∧ volume (square s) ≠ ∞ := by
  rw [area hs.le]
  simp [hs]

theorem fraction_meas {s : ℝ} (hs : 0<s) (r : ℝ) : Measurable (fraction s r) :=
  (CoveragePlane.measurable_overlap _ r (vol hs).1 (vol hs).2).ennreal_toReal

theorem fraction_as_area {s : ℝ} (hs : 0<s) (r : ℝ) (z : ℂ) :
    fraction s r z = volume.real (closedBall z r ∩ square s)/s^2 := by
  simp [fraction,CoverageLaw.overlap,area hs.le,measureReal_def,ENNReal.toReal_ofReal hs.le]

theorem fraction_le_one {s : ℝ} (hs : 0<s) (r : ℝ) (z : ℂ) : fraction s r z ≤ 1 := by
  let := CoverageLaw.center_prob (vol hs).1 (vol hs).2
  unfold fraction
  rw [← CoverageLaw.center_ball,← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one

noncomputable def direction (θ : ℝ) : ℂ := -Complex.exp ((θ:ℂ)*Complex.I)

theorem dir_norm (θ : ℝ) : ‖direction θ‖=1 := by simp [direction]

theorem dir_re (θ : ℝ) : (direction θ).re = -cos θ := by simp [direction,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]

theorem dir_im (θ : ℝ) : (direction θ).im = -sin θ := by simp [direction,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]

theorem corner_cap {s r θ : ℝ} (hs : 0<s) (hr : 0<r) (hθ : θ ∈ Ioo 0 (π/2)) :
    CoverageAsymptotic.CapAt 2 (some (1/(2*s^2*cos θ*sin θ)))
      (fun δ => fraction s r ((r-δ) • direction θ)) := by
  have hx : 0<cos θ := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1,pi_pos],hθ.2⟩
  have hy : 0<sin θ := sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2,pi_pos])
  refine ⟨by positivity,?_⟩
  have H := square_vertex_area hs hr (dir_norm θ) (by rw [dir_re]; linarith) (by rw [dir_im]; linarith)
  rw [dir_re,dir_im] at H
  have H' := H.div_const (s^2)
  convert H' using 1
  · funext δ
    simp only [fraction_as_area hs,Real.rpow_two]
    exact div_right_comm ..
  · field_simp

theorem edge_cap {s r x : ℝ} (hs : 0<s) (hr : 0<r) (hx : x ∈ Ioo 0 s) :
    CoverageAsymptotic.CapAt 2 none
      (fun δ => fraction s r ((x:ℂ)+(r-δ) • (-Complex.I))) := by
  let h := min x (s-x)
  have hh : 0<h := lt_min hx.1 (sub_pos.mpr hx.2)
  have hout (z : ℂ) (hz : (x:ℂ)+(-Complex.I)*z ∈ square s) : z.re ≤ 0 := by
    have hi := hz.2.1
    simp [Complex.mul_im] at hi
    linarith
  have hin (z : ℂ) (hz : z ∈ CoverageEdge.rectangle s h) : (x:ℂ)+(-Complex.I)*z ∈ square s := by
    rcases hz with ⟨h1,h2,h3⟩
    change _ ∈ Icc 0 s ∧ _ ∈ Icc 0 s
    simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,
      Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,mem_Icc]
    have hb := abs_le.mp h3
    have ha : h ≤ x := min_le_left ..; have hc : h ≤ s-x := min_le_right ..
    constructor <;> constructor <;> linarith
  have H := CoverageEdge.oriented_div_sq (by simp : ‖-Complex.I‖=1) hr hs hh hout hin
  have H' := H.atTop_mul_const (by positivity : 0<(s^2)⁻¹)
  apply H'.congr
  intro δ
  simp only [fraction_as_area hs,Real.rpow_two,←div_eq_mul_inv]
  exact div_right_comm ..

theorem layer {s r l : ℝ} (hs : 0<s) (hr : 0<r)
    (z u : ℝ → ℂ) (b : ℝ → Option ℝ) (J : ℝ → ℝ) (J₀ K : ℝ)
    (mz : Measurable z) (mu : Measurable u) (mJ : Measurable J) (hK : 0≤K)
    (hz : ∀ θ ∈ Ioo 0 l, z θ ∈ square s) (hu : ∀ θ ∈ Ioo 0 l, ‖u θ‖=1)
    (hj : ∀ δ ∈ Ioc 0 r, |J δ| ≤ K) (hj₀ : Tendsto J (𝓝[>] 0) (𝓝 J₀))
    (hb : ∀ θ ∈ Ioo 0 l, CoverageAsymptotic.CapAt 2 (b θ)
      (fun δ => fraction s r (z θ + (r-δ) • u θ))) :
    Tendsto (fun n : ℕ => (n:ℝ)^(1/2:ℝ) * ∫ θ in Ioo 0 l,
      ∫ δ in Ioc 0 r, J δ * (1-fraction s r (z θ + (r-δ) • u θ))^n)
      atTop (𝓝 (∫ θ in Ioo 0 l, J₀*CoverageAsymptotic.coefficient 2 (b θ))) := by
  let μ := (volume : Measure ℝ).restrict (Ioo 0 l)
  let c := 1/(max (2*s) r)^2
  have hc : 0<c := by dsimp [c]; have := hr.trans_le (le_max_right (2*s) r); positivity
  have hm : Measurable (fun p : ℝ × ℝ => fraction s r (z p.1 + (r-p.2) • u p.1)) :=
    (fraction_meas hs r).comp ((mz.comp measurable_fst).add
      ((measurable_const.sub measurable_snd).smul (mu.comp measurable_fst)))
  have low (θ : ℝ) (hθ : θ ∈ Ioo 0 l) (δ : ℝ) (hd : δ ∈ Ioc 0 r) :
      c * δ^(2:ℝ) ≤ fraction s r (z θ+(r-δ) • u θ) := by
    rw [Real.rpow_two]
    apply CoverageConvex.uniform_lower (convex_square s) (vol hs).1 (vol hs).2 (hz θ hθ) hr
      (fun y hy => diameter (hz θ hθ) hy) ⟨hd.1.le,hd.2⟩
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,hu θ hθ, mul_one,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hd.2)]
  let _ : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have haa : ∀ᵐ θ : ℝ ∂μ, θ ∈ Ioo 0 l := ae_restrict_mem measurableSet_Ioo
  exact CoverageAsymptotic.boundary μ (fun θ δ => fraction s r (z θ+(r-δ) • u θ))
    (fun _ δ => J δ) b (fun _ => J₀) (by norm_num) hr hc hK hm (mJ.comp measurable_snd)
    (Eventually.of_forall fun _ δ _ => fraction_le_one hs r _)
    (haa.mono fun θ hθ => low θ hθ) (Eventually.of_forall fun _ => hj)
    (haa.mono fun θ hθ => hb θ hθ) (Eventually.of_forall fun _ => hj₀)

theorem corner_layer {s r : ℝ} (hs : 0<s) (hr : 0<r) :
    Tendsto (fun n : ℕ => (n:ℝ)^(1/2:ℝ) * ∫ θ in Ioo 0 (π/2),
      ∫ δ in Ioc 0 r, (r-δ) * (1-fraction s r ((r-δ) • direction θ))^n)
      atTop (𝓝 (∫ θ in Ioo 0 (π/2), r*CoverageAsymptotic.coefficient 2
        (some (1/(2*s^2*cos θ*sin θ))))) := by
  have hlim : Tendsto (fun δ : ℝ => r-δ) (𝓝[>] 0) (𝓝 r) := by
    have H : Tendsto (fun δ : ℝ => r-δ) (𝓝[>] 0) (𝓝 (r-0)) :=
      (tendsto_const_nhds (x:=r)).sub nhdsWithin_le_nhds
    simpa only [sub_zero] using H
  have H := layer (l:=π/2) hs hr (fun _ => 0) direction (fun θ => some (1/(2*s^2*cos θ*sin θ)))
    (fun δ => r-δ) r r measurable_const (by unfold direction; fun_prop)
    (measurable_const.sub measurable_id) hr.le (fun _ _ => by simp [square,hs.le])
    (fun θ _ => dir_norm θ) (fun δ hd => by rw [abs_of_nonneg (sub_nonneg.mpr hd.2)]; linarith [hd.1])
    hlim (fun θ hθ => by simpa only [zero_add] using corner_cap hs hr hθ)
  simpa only [zero_add] using H

theorem side_layer {s r : ℝ} (hs : 0<s) (hr : 0<r) :
    Tendsto (fun n : ℕ => (n:ℝ)^(1/2:ℝ) * ∫ x in Ioo 0 s,
      ∫ δ in Ioc 0 r, (1-fraction s r ((x:ℂ)+(r-δ) • (-Complex.I)))^n)
      atTop (𝓝 0) := by
  have H := layer (l:=s) hs hr (fun x => (x:ℂ)) (fun _ => -Complex.I) (fun _ => none)
    (fun _ => 1) 1 1 Complex.continuous_ofReal.measurable measurable_const measurable_const
    zero_le_one (fun x hx => by exact ⟨⟨hx.1.le,hx.2.le⟩,⟨le_rfl,hs.le⟩⟩)
    (fun _ _ => by simp) (fun _ _ => by norm_num) tendsto_const_nhds
    (fun x hx => edge_cap hs hr hx)
  simpa [CoverageAsymptotic.coefficient] using H

end CoverageSquare

namespace CoverageSquareGamma
open Set MeasureTheory Real
open scoped Interval

theorem real_beta (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    (∫ x in Ioo (0:ℝ) 1, x^(u-1) * (1-x)^(v-1)) =
      Real.Gamma u * Real.Gamma v / Real.Gamma (u+v) := by
  apply Complex.ofReal_inj.mp
  calc
    _ = Complex.betaIntegral (u:ℂ) (v:ℂ) := by
      rw [← integral_complex_ofReal,Complex.betaIntegral,intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo (fun x hx => ?_)
      rw [Complex.ofReal_mul,Complex.ofReal_cpow hx.1.le,Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le)]
      push_cast
      rfl
    _ = _ := by
      rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa using hu) (by simpa using hv)]
      push_cast
      simp only [Complex.Gamma_ofReal, ← Complex.ofReal_add]

private theorem half_power {x : ℝ} (hx : 0 < x) :
    x * (x^2)^(-(1/4):ℝ) = Real.sqrt x := by
  calc
    _ = x^(1:ℝ) * x^((2:ℝ)*(-(1/4))) := by rw [Real.rpow_one,Real.rpow_mul hx.le,Real.rpow_two]
    _ = x^(1+2*(-(1/4)):ℝ) := (Real.rpow_add hx _ _).symm
    _ = _ := by rw [Real.sqrt_eq_rpow]; norm_num

private theorem gamma_three_halves : Real.Gamma (3/2) = Real.sqrt Real.pi/2 := by
  rw [show (3/2:ℝ)=1/2+1 by norm_num,Real.Gamma_add_one (by norm_num : (1/2:ℝ) ≠ 0),Real.Gamma_one_half_eq]
  ring

theorem angular :
    (∫ θ in Ioo (0:ℝ) (Real.pi/2), Real.sqrt (Real.cos θ * Real.sin θ)) =
      (Real.Gamma (3/4))^2 / Real.sqrt Real.pi := by
  let g (t : ℝ) := t^(-(1/4):ℝ)*(1-t)^(-(1/4):ℝ)
  have hp : 0 < Real.pi/2 := by positivity
  have pos {t : ℝ} (ht : t ∈ Ioo 0 (Real.pi/2)) : 0 < Real.sin t ∧ 0 < Real.cos t :=
    ⟨Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2]), Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1],ht.2⟩⟩
  have sub := integral_Icc_deriv_smul_of_deriv_nonneg (f := fun t : ℝ => (Real.sin t)^2)
      (f' := fun t => 2*Real.sin t*Real.cos t) (g := g) (a := 0) (b := Real.pi/2) (by fun_prop)
      (fun t _ => by simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_def] using (Real.hasDerivAt_sin t).pow 2)
      (fun t ht => mul_nonneg (mul_nonneg zero_le_two (pos ht).1.le) (pos ht).2.le) hp.le
  simp only [Real.sin_zero,Real.sin_pi_div_two,zero_pow (by decide : (2:ℕ)≠0),one_pow,
    integral_Icc_eq_integral_Ioo, smul_eq_mul] at sub
  have integrand {t : ℝ} (ht : t ∈ Ioo 0 (Real.pi/2)) : 2*Real.sin t*Real.cos t*g (Real.sin t^2) =
      2*Real.sqrt (Real.cos t * Real.sin t) := by
    obtain ⟨hs,hc⟩ := pos ht
    have e : 1-Real.sin t^2=Real.cos t^2 := by linarith [Real.sin_sq_add_cos_sq t]
    dsimp only [g]
    rw [e,Real.sqrt_mul hc.le,← half_power hs,← half_power hc]
    ring
  have beta : (∫ u in Ioo (0:ℝ) 1, g u) = Real.Gamma (3/4)^2/(Real.sqrt Real.pi/2) := by
    simpa only [g,show (3/4:ℝ)-1= -(1/4) by norm_num,show (3/4:ℝ)+(3/4)=3/2 by norm_num,
      ← sq,gamma_three_halves] using real_beta (3/4) (3/4) (by norm_num) (by norm_num)
  rw [setIntegral_congr_fun measurableSet_Ioo (fun t ht => integrand ht), integral_const_mul, beta] at sub
  linarith [show (Real.Gamma (3/4)^2 / (Real.sqrt Real.pi/2)) =
    2 * (Real.Gamma (3/4)^2 / Real.sqrt Real.pi) by ring]

private theorem inverse_half (x : ℝ) (hx : 0 < x) : (1/x)^(-1/2:ℝ) = Real.sqrt x := by
  rw [one_div,Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, Real.sqrt_eq_rpow]
  norm_num

theorem square_constant (s r : ℝ) (hs : 0 < s) (hr : 0 < r) :
    4 * (∫ θ in Ioo (0:ℝ) (Real.pi/2), r * CoverageAsymptotic.coefficient 2
      (some (1/(2*s^2*Real.cos θ*Real.sin θ)))) =
    2*Real.sqrt 2*r*s*(Real.Gamma (3/4))^2 := by
  have eq {t : ℝ} (ht : t ∈ Ioo 0 (Real.pi/2)) :
      r * CoverageAsymptotic.coefficient 2 (some (1/(2*s^2*Real.cos t*Real.sin t))) =
      (r*(Real.sqrt 2*s)*(Real.sqrt Real.pi/2))*Real.sqrt (Real.cos t*Real.sin t) := by
    have hc := Real.cos_pos_of_mem_Ioo (show t ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from
      ⟨by linarith [ht.1, Real.pi_pos],ht.2⟩)
    have hsin := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2,Real.pi_pos])
    simp only [CoverageAsymptotic.coefficient,show (1/2:ℝ)+1=3/2 by norm_num,gamma_three_halves]
    rw [inverse_half _ (by positivity), mul_assoc (2*s^2),
      Real.sqrt_mul (by positivity : (0:ℝ) ≤ 2*s^2), Real.sqrt_mul zero_le_two, Real.sqrt_sq hs.le]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo (fun t ht => eq ht),integral_const_mul,angular]
  field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]
  ring

theorem half_side (s : ℝ) (hs : 0 < s) :
    4 * (∫ θ in Ioo (0:ℝ) (Real.pi/2), (s/2) * CoverageAsymptotic.coefficient 2
      (some (1/(2*s^2*Real.cos θ*Real.sin θ)))) = Real.sqrt 2*s^2*(Real.Gamma (3/4))^2 := by
  rw [square_constant s (s/2) hs (by positivity)]
  ring

end CoverageSquareGamma

namespace CoverageSquarePartition
open Set MeasureTheory Metric Filter Real
open scoped ENNReal Topology Pointwise

def square (s : ℝ) : Set ℂ := {z | z.re ∈ Icc 0 s ∧ z.im ∈ Icc 0 s}
def parallel (s r : ℝ) : Set ℂ := {z | ∃ y ∈ square s, dist z y ≤ r}
def zone (s : ℝ) : Set ℂ := {z | z.re ≤ s ∧ z.im < 0}
def side (s r : ℝ) : Set ℂ := {z | z.re ∈ Icc 0 s ∧ z.im ∈ Ico (-r) 0}
def sector (r : ℝ) : Set ℂ := {z | z.re < 0 ∧ z.im < 0 ∧ ‖z‖ ≤ r}
noncomputable def turn (s : ℝ) (z : ℂ) : ℂ := s + Complex.I*z

@[simp] theorem turn_re (s : ℝ) (z : ℂ) : (turn s z).re = s-z.im := by simp [turn,Complex.mul_re,sub_eq_add_neg]
@[simp] theorem turn_im (s : ℝ) (z : ℂ) : (turn s z).im = z.re := by simp [turn,Complex.mul_im]

theorem square_compact (s:ℝ) : IsCompact (square s) := by
  have h : square s = Complex.equivRealProdCLM.symm '' (Icc 0 s ×ˢ Icc 0 s) := by
    ext z
    exact ⟨fun hz => ⟨(z.re,z.im),hz,Complex.ext rfl rfl⟩, fun ⟨p,hp,heq⟩ => by subst z; exact hp⟩
  rw [h]; exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous

theorem parallel_compact (s r : ℝ) : IsCompact (parallel s r) := by
  have heq : parallel s r = square s + closedBall 0 r := by
    ext z; constructor
    · rintro ⟨y,hy,hd⟩
      exact ⟨y,hy,z-y,by simpa [Metric.mem_closedBall,dist_eq_norm] using hd,by abel_nf⟩
    · rintro ⟨y,hy,w,hw,rfl⟩
      exact ⟨y,hy,by simpa [Metric.mem_closedBall,dist_eq_norm] using hw⟩
  rw [heq]; exact (square_compact s).add (isCompact_closedBall _ _)

theorem square_subset {s r : ℝ} (hr : 0≤r) : square s ⊆ parallel s r :=
  fun z hz => ⟨z,hz,by simpa using hr⟩

theorem square_turn (s:ℝ) (z:ℂ) : turn s z ∈ square s ↔ z ∈ square s := by
  simp only [square,mem_ofPred_eq,turn_re,turn_im,mem_Icc]; constructor <;> rintro ⟨⟨_,_⟩,_,_⟩ <;> exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem turn_dist (s:ℝ) (z w:ℂ) : dist (turn s z) (turn s w) = dist z w := by
  simp [turn,dist_eq_norm,←mul_sub]

theorem turn_four (s : ℝ) (z : ℂ) : turn s (turn s (turn s (turn s z)))=z := by
  apply Complex.ext <;> simp

theorem parallel_turn (s r : ℝ) (z:ℂ) : turn s z ∈ parallel s r ↔ z ∈ parallel s r := by
  constructor
  · rintro ⟨w,hw,hd⟩
    let y := turn s (turn s (turn s w))
    have hy : turn s y = w := turn_four s w
    exact ⟨y,(square_turn s y).mp (hy ▸ hw),by rwa [←turn_dist s z y,hy]⟩
  · rintro ⟨y,hy,hd⟩
    exact ⟨turn s y,(square_turn s y).mpr hy,by rwa [turn_dist]⟩

theorem turn_mp (s : ℝ) : MeasurePreserving (turn s) volume volume := by
  let i : Circle := ⟨Complex.I,mem_sphere_zero_iff_norm.mpr (by simp)⟩
  exact (measurePreserving_add_left volume (s:ℂ)).comp ((_root_.rotation i).measurePreserving)

theorem turn_emb (s : ℝ) : MeasurableEmbedding (turn s) := by
  let i : Circle := ⟨Complex.I,mem_sphere_zero_iff_norm.mpr (by simp)⟩
  exact (MeasurableEquiv.addLeft (s:ℂ)).measurableEmbedding.comp
    ((_root_.rotation i).toHomeomorph.toMeasurableEquiv.measurableEmbedding)

theorem zone_meas (s : ℝ) : MeasurableSet (zone s) :=
  (measurableSet_le Complex.measurable_re measurable_const).inter
    (measurableSet_lt Complex.measurable_im measurable_const)

theorem side_meas (s r : ℝ) : MeasurableSet (side s r) :=
  (measurableSet_Icc.preimage Complex.measurable_re).inter
    (measurableSet_Ico.preimage Complex.measurable_im)

theorem sector_meas (r : ℝ) : MeasurableSet (sector r) :=
  (measurableSet_lt Complex.measurable_re measurable_const).inter
    ((measurableSet_lt Complex.measurable_im measurable_const).inter
    (measurableSet_le measurable_norm measurable_const))

theorem zone_geometry {s r : ℝ} (hs : 0≤ s) :
    zone s ∩ parallel s r = side s r ∪ sector r := by
  ext z; constructor
  · rintro ⟨⟨hx,hy⟩,w,hw,hd⟩
    by_cases hx' : 0≤z.re
    · left
      have h := (Complex.abs_im_le_norm (z-w)).trans (show ‖z-w‖ ≤ r by simpa [dist_eq_norm] using hd)
      exact ⟨⟨hx',hx⟩,by linarith [hw.2.1,(abs_le.mp h).1, Complex.sub_im z w],hy⟩
    · right
      refine ⟨lt_of_not_ge hx',hy,le_trans ?_ hd⟩
      rw [dist_eq_norm,←sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),Complex.sq_norm,Complex.sq_norm]
      simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
      nlinarith only [sq_nonneg w.re,sq_nonneg w.im,mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hx') hw.1.1,
        mul_nonpos_of_nonpos_of_nonneg hy.le hw.2.1]
  · rintro (hz|hz)
    · obtain ⟨⟨hx0,hx1⟩,hy0,hy1⟩ := hz
      refine ⟨⟨hx1,hy1⟩,(z.re:ℂ),⟨⟨hx0,hx1⟩,by simpa using hs⟩,?_⟩
      have heq : z-(z.re:ℂ) = z.im*Complex.I := by apply Complex.ext <;> simp
      rw [dist_eq_norm,heq,norm_mul]; simp [abs_of_neg hy1]; linarith
    · obtain ⟨hx,hy,hn⟩ := hz
      exact ⟨⟨hx.le.trans hs,hy⟩,0,by simpa [square] using hs,by simpa using hn⟩

theorem orbit_integral {s : ℝ} (hs : 0≤ s) (F : ℂ→ℝ) (hF : Integrable F)
    (hsym : ∀ z, F (turn s z)=F z) :
    (∫ z, F z) = (∫ z in square s,F z) + 4*(∫ z in zone s,F z) := by
  classical
  let G := (zone s).indicator F
  let H := (square s).indicator F
  have hg : Integrable G := hF.indicator (zone_meas s)
  have hh : Integrable H := hF.indicator (square_compact s).isClosed.measurableSet
  have hcomp {g : ℂ→ℝ} (h : Integrable g) : Integrable (fun z => g (turn s z)) :=
    ((turn_mp s).integrable_comp_emb (turn_emb s)).mpr h
  have hchange (g : ℂ→ℝ) : (∫ z, g (turn s z)) = ∫ z, g z := (turn_mp s).integral_comp (turn_emb s) g
  have heq : F = fun z => H z+G z+G (turn s z)+G (turn s (turn s z))+G (turn s (turn s (turn s z))) := by
    funext z
    simp only [H,G,Set.indicator,square,zone,mem_ofPred_eq,mem_Icc,turn_re,turn_im,hsym]
    split_ifs <;> grind
  calc
    _ = ∫ z, H z+G z+G (turn s z)+G (turn s (turn s z))+G (turn s (turn s (turn s z))) :=
      congrArg (fun k : ℂ → ℝ => ∫ z, k z) heq
    _ = _ := by
      rw [integral_add (f:=fun z => H z+G z+G (turn s z)+G (turn s (turn s z))) ((((hh.add hg).add (hcomp hg)).add (hcomp (hcomp hg)))) (hcomp (hcomp (hcomp hg))),
        integral_add (f:=fun z => H z+G z+G (turn s z)) (((hh.add hg).add (hcomp hg))) (hcomp (hcomp hg)),
        integral_add (f:=fun z => H z+G z) (hh.add hg) (hcomp hg),integral_add hh hg]
      rw [hchange (fun z=>G (turn s (turn s z))),hchange (fun z=>G (turn s z)),hchange G]
      simp only [H,G,integral_indicator (zone_meas s),integral_indicator (square_compact s).isClosed.measurableSet]
      ring

theorem physical_partition {s r : ℝ} (hs : 0 ≤ s) (hr : 0≤r) (f : ℂ → ℝ)
    (hi : IntegrableOn f (parallel s r)) (hsym : ∀ z, f (turn s z)=f z) :
    (∫ z in parallel s r,f z) = (∫ z in square s,f z) +
      4*((∫ z in side s r,f z)+(∫ z in sector r,f z)) := by
  classical
  have hm := (parallel_compact s r).isClosed.measurableSet
  have hdis : Disjoint (side s r) (sector r) := Set.disjoint_left.mpr fun z h g => g.1.not_ge h.1.1
  have hsub : side s r ∪ sector r ⊆ parallel s r := zone_geometry hs ▸ inter_subset_right
  have h := orbit_integral hs ((parallel s r).indicator f) (hi.integrable_indicator hm) (by
    intro z; simp only [Set.indicator,parallel_turn,hsym])
  rw [integral_indicator hm,setIntegral_indicator hm,setIntegral_indicator hm,
    inter_eq_left.mpr (square_subset hr),zone_geometry hs,
    setIntegral_union hdis (sector_meas r) (hi.mono_set (subset_union_left.trans hsub))
      (hi.mono_set (subset_union_right.trans hsub))] at h
  exact h

noncomputable def sidePoint (r x δ : ℝ) : ℂ := ⟨x,δ-r⟩
noncomputable def direction (θ : ℝ) : ℂ := -(Real.cos θ + Real.sin θ*Complex.I)
noncomputable def sectorPoint (r θ δ : ℝ) : ℂ := (r-δ) • direction θ

theorem side_integral {s r : ℝ} (hr : 0≤r) (f : ℂ → ℝ) (hi : IntegrableOn f (side s r)) :
    (∫ z in side s r,f z) =
      ∫ x in Icc 0 s, ∫ δ in Ioc 0 r,f (sidePoint r x δ) := by
  let E := Complex.measurableEquivRealProd.symm
  have heq : E ⁻¹' side s r = Icc 0 s ×ˢ Ico (-r) 0 := by rfl
  have h := Complex.volume_preserving_equiv_real_prod.symm
  have hcoord := h.setIntegral_preimage_emb E.measurableEmbedding f (side s r)
  have hi' := (h.integrableOn_comp_preimage E.measurableEmbedding).mpr hi
  change IntegrableOn (f ∘ E) (E ⁻¹' side s r) (volume.prod volume) at hi'
  change (∫ p in E ⁻¹' side s r, (f ∘ E) p ∂volume.prod volume) = _ at hcoord
  rw [heq] at hi' hcoord
  rw [← hcoord, setIntegral_prod (f ∘ E) hi']
  apply setIntegral_congr_fun measurableSet_Icc
  intro x _
  change (∫ y in Ico (-r) 0, f (⟨x,y⟩ : ℂ)) = ∫ δ in Ioc 0 r, f (sidePoint r x δ)
  rw [integral_Ico_eq_integral_Ioc, ←intervalIntegral.integral_of_le (by linarith : -r≤0),
    ←intervalIntegral.integral_of_le hr]
  symm
  simpa [sidePoint,E,Function.comp_def] using
    (intervalIntegral.integral_comp_sub_right (a:=0) (b:=r) (f:=fun y : ℝ => f (⟨x,y⟩ : ℂ)) r)

private theorem neg_polar_mem {r : ℝ} (p : ℝ×ℝ) (hp : p ∈ polarCoord.target) :
    -Complex.polarCoord.symm p ∈ sector r ↔ p ∈ Ioc 0 r ×ˢ Ioo 0 (π/2) := by
  have hρ : 0<p.1 := hp.1
  have hθ₁ : -π<p.2 := hp.2.1
  have hθ₂ : p.2<π := hp.2.2
  have hXY : (-Complex.polarCoord.symm p).re = -(p.1*cos p.2) ∧
      (-Complex.polarCoord.symm p).im = -(p.1*sin p.2) := by
    constructor <;> simp only [Complex.polarCoord_symm_apply,Complex.neg_re,Complex.neg_im,
      Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im] <;> ring
  change ((_ < 0 ∧ _ < 0 ∧ ‖-Complex.polarCoord.symm p‖ ≤ r) ↔ _)
  rw [hXY.1,hXY.2,norm_neg,Complex.norm_polarCoord_symm,abs_of_pos hρ]
  constructor
  · rintro ⟨hx,hy,hr⟩
    have hc := (mul_pos_iff_of_pos_left hρ).mp (neg_neg_iff_pos.mp hx)
    have hs := (mul_pos_iff_of_pos_left hρ).mp (neg_neg_iff_pos.mp hy)
    exact ⟨⟨hρ,hr⟩,lt_of_not_ge (fun h => hs.not_ge (sin_nonpos_of_nonpos_of_neg_pi_le h hθ₁.le)),
      lt_of_not_ge (fun h => hc.not_ge (cos_nonpos_of_pi_div_two_le_of_le h (by linarith [pi_pos])))⟩
  · rintro ⟨⟨_,hr⟩,hθ₀,hθh⟩
    exact ⟨neg_neg_of_pos (mul_pos hρ (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hθh⟩)),
      neg_neg_of_pos (mul_pos hρ (sin_pos_of_pos_of_lt_pi hθ₀ hθ₂)),hr⟩

theorem sector_integral {r B : ℝ} (hr : 0≤r) (f : ℂ → ℝ)
    (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) :
    (∫ z in sector r,f z) =
    ∫ θ in Ioo 0 (π/2), ∫ δ in Ioc 0 r,(r-δ)*f (sectorPoint r θ δ) := by
  classical
  let P : Set (ℝ×ℝ) := Ioc 0 r ×ˢ Ioo 0 (π/2)
  let G := fun p : ℝ×ℝ => p.1*f (-Complex.polarCoord.symm p)
  have hP : MeasurableSet P := measurableSet_Ioc.prod measurableSet_Ioo
  have hsub : P ⊆ polarCoord.target := by
    rintro p ⟨hp,ht⟩
    exact ⟨hp.1,by linarith [ht.1,pi_pos],by linarith [ht.2,pi_pos]⟩
  have first : (∫ z in sector r,f z) = ∫ p in P,G p := by
    calc
      _ = ∫ z : ℂ, (sector r).indicator f (-z) := by rw [integral_neg_eq_self,integral_indicator (sector_meas r)]
      _ = ∫ p in polarCoord.target, p.1 • (sector r).indicator f (-Complex.polarCoord.symm p) :=
        (Complex.integral_comp_polarCoord_symm _).symm
      _ = ∫ p in polarCoord.target, P.indicator G p := by
        apply setIntegral_congr_fun polarCoord.open_target.measurableSet
        intro p hp
        change p.1 • (sector r).indicator f (-Complex.polarCoord.symm p) = P.indicator G p
        have he := neg_polar_mem (r:=r) p hp
        by_cases hz : p∈P
        · rw [Set.indicator_of_mem (he.mpr hz),Set.indicator_of_mem hz]; rfl
        · rw [Set.indicator_of_notMem (fun h => hz (he.mp h)),Set.indicator_of_notMem hz,smul_zero]
      _ = _ := by rw [setIntegral_indicator hP,inter_eq_right.mpr hsub]
  let K := fun p : ℝ×ℝ => G p.swap
  have hmeas : Measurable K := by
    dsimp [K,G]
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  have hi : IntegrableOn K (Ioo 0 (π/2) ×ˢ Ioc 0 r) (volume.prod volume) := by
    apply IntegrableOn.of_bound (by rw [Measure.prod_prod,Real.volume_Ioo,Real.volume_Ioc]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) hmeas.aestronglyMeasurable (r*B)
    filter_upwards [ae_restrict_mem (μ:=volume.prod volume) (measurableSet_Ioo.prod measurableSet_Ioc)] with p hp
    dsimp [K,G]
    rw [abs_mul,abs_of_pos hp.2.1]
    exact mul_le_mul hp.2.2 (hB _) (abs_nonneg _) hr
  rw [first]
  change (∫ p in Ioc 0 r ×ˢ Ioo 0 (π/2),G p ∂volume.prod volume) = _
  rw [←setIntegral_prod_swap]
  change (∫ p in Ioo 0 (π/2) ×ˢ Ioc 0 r,K p ∂volume.prod volume) = _
  rw [setIntegral_prod K hi]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro θ _
  let g := fun ρ : ℝ => ρ*f (ρ • direction θ)
  change (∫ ρ in Ioc 0 r, K (θ,ρ)) = ∫ δ in Ioc 0 r,g (r-δ)
  have hg (ρ : ℝ) : K (θ,ρ) = g ρ := by
    change ρ*f (-Complex.polarCoord.symm (ρ,θ)) = ρ*f (ρ • direction θ)
    congr 2
    rw [Complex.polarCoord_symm_apply]; simp only [direction,Complex.real_smul,mul_neg]
  simp_rw [hg]
  rw [←intervalIntegral.integral_of_le hr,←intervalIntegral.integral_of_le hr]
  simpa only [sub_self,sub_zero] using (intervalIntegral.integral_comp_sub_left (a:=0) (b:=r) (f:=g) r).symm

theorem overlap_turn (s r : ℝ) (z : ℂ) :
    volume (closedBall (turn s z) r ∩ square s) = volume (closedBall z r ∩ square s) := by
  have heq : (turn s) ⁻¹' (closedBall (turn s z) r ∩ square s) = closedBall z r ∩ square s := by
    ext x; change (dist (turn s x) (turn s z) ≤ r ∧ turn s x ∈ square s) ↔ _
    rw [turn_dist,square_turn]; rfl
  rw [← (turn_mp s).measure_preimage
    (measurableSet_closedBall.inter (square_compact s).isClosed.measurableSet).nullMeasurableSet,heq]

theorem overlap_outside {s r : ℝ} {z : ℂ} (h : z ∉ parallel s r) :
    volume (closedBall z r ∩ square s) = 0 := by
  have heq : closedBall z r ∩ square s = ∅ := eq_empty_iff_forall_notMem.mpr fun w hw =>
    h ⟨w,hw.2,by rw [dist_comm]; exact hw.1⟩
  simp [heq]

theorem square_area {s : ℝ} (hs : 0 ≤ s) : volume.real (square s) = s^2 := by
  have h : square s = Complex.measurableEquivRealProd ⁻¹' (Icc 0 s ×ˢ Icc 0 s) := rfl
  rw [measureReal_def,h,Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet]
  change (volume.prod volume).real (Icc 0 s ×ˢ Icc 0 s) = _
  rw [measureReal_prod_prod,Real.volume_real_Icc_of_le hs, sub_zero,pow_two]

theorem coordinates {s r B : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (f : ℂ → ℝ)
    (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) (hsym : ∀ z, f (turn s z)=f z) :
    (∫ z in parallel s r,f z) = (∫ z in square s,f z) +
      4*((∫ x in Icc 0 s, ∫ δ in Ioc 0 r,f (sidePoint r x δ)) +
        ∫ θ in Ioo 0 (π/2), ∫ δ in Ioc 0 r,(r-δ)*f (sectorPoint r θ δ)) := by
  have hi : IntegrableOn f (parallel s r) := IntegrableOn.of_bound
    (parallel_compact s r).measure_lt_top hf.aestronglyMeasurable B (Eventually.of_forall hB)
  have hsub : side s r ∪ sector r ⊆ parallel s r := zone_geometry hs ▸ inter_subset_right
  rw [physical_partition hs hr _ hi hsym,side_integral hr _ (hi.mono_set (subset_union_left.trans hsub)),
    sector_integral hr _ hf hB]

theorem parallel_area {s r : ℝ} (hs : 0 ≤ s) (hr : 0≤r) :
    volume.real (parallel s r) = s^2+4*s*r+π*r^2 := by
  have h := coordinates (B:=1) hs hr (fun _ => 1) measurable_const (by simp) (by simp)
  have hlin : (∫ δ in Ioc 0 r,r-δ) = r^2/2 := by
    rw [←intervalIntegral.integral_of_le hr,intervalIntegral.integral_sub
      (f:=fun _ : ℝ => r) (g:=fun t : ℝ => t) (intervalIntegrable_const) (continuous_id.intervalIntegrable ..),
      intervalIntegral.integral_const,integral_id]
    simp; ring
  simp only [Real.volume_real_Ioc_of_le hr,sub_zero,mul_one,hlin,
    integral_const,measureReal_restrict_apply_univ,Real.volume_real_Icc_of_le hs,
    Real.volume_real_Ioo_of_le (show 0 ≤ π/2 by positivity),square_area hs,smul_eq_mul] at h
  linarith

end CoverageSquarePartition

namespace CoverageSquareAnswer
open CoverageSquare CoveragePolygon Filter Set MeasureTheory Metric Real
open scoped Topology ENNReal

private theorem side_eq (r x δ : ℝ) :
    CoverageSquarePartition.sidePoint r x δ = (x:ℂ)+(r-δ) • (-Complex.I) := by
  apply Complex.ext <;> simp [CoverageSquarePartition.sidePoint,Complex.real_smul,Complex.mul_re,Complex.mul_im]

private theorem sector_eq (r θ δ : ℝ) :
    CoverageSquarePartition.sectorPoint r θ δ = (r-δ) • direction θ := by
  simp [CoverageSquarePartition.sectorPoint,CoverageSquarePartition.direction,direction,
    Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]

theorem square_deficit {s r : ℝ} (hs : 0<s) (hr : 0<r) (n : ℕ) :
    s^2+4*s*r+π*r^2 - (CoverageLaw.expected (CoverageLaw.centerLaw (square s)) n r).toReal =
      (∫ z in square s,(1-fraction s r z)^n) +
      4*((∫ x in Ioo 0 s,∫ δ in Ioc 0 r,(1-fraction s r ((x:ℂ)+(r-δ) • (-Complex.I)))^n) +
         ∫ θ in Ioo 0 (π/2),∫ δ in Ioc 0 r,(r-δ)*(1-fraction s r ((r-δ) • direction θ))^n) := by
  let f := fun z => (1-fraction s r z)^n
  have hm : Measurable f := (measurable_const.sub (fraction_meas hs r)).pow_const n
  have hb (z : ℂ) : |f z| ≤ 1 := by
    have h := fraction_le_one hs r z
    have h0 : 0 ≤ fraction s r z := ENNReal.toReal_nonneg
    rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr h) n)]
    exact pow_le_one₀ (sub_nonneg.mpr h) (by linarith)
  have hsym (z : ℂ) : f (CoverageSquarePartition.turn s z) = f z := by
    dsimp [f,fraction,CoverageLaw.overlap]
    rw [show volume (closedBall (CoverageSquarePartition.turn s z) r ∩ square s) =
      volume (closedBall z r ∩ square s) from CoverageSquarePartition.overlap_turn s r z]
  have hv : volume (square s) ≠ 0 ∧ volume (square s) ≠ ∞ := by rw [area hs.le]; simp [hs]
  have hu := CoverageSquarePartition.parallel_compact s r
  have hout (z : ℂ) (hz : z ∉ CoverageSquarePartition.parallel s r) :
      CoverageLaw.overlap (square s) r z=0 := by
    unfold CoverageLaw.overlap
    rw [show volume (closedBall z r ∩ square s)=0 from CoverageSquarePartition.overlap_outside hz,ENNReal.zero_div]
  have he := CoveragePlane.expected_defect hv.1 hv.2 hu.isClosed.measurableSet hu.measure_lt_top.ne hout n
  rw [CoverageSquarePartition.parallel_area hs.le hr.le] at he
  rw [he]
  change (∫ z in CoverageSquarePartition.parallel s r,f z) = _
  rw [CoverageSquarePartition.coordinates hs.le hr.le f hm hb hsym, integral_Icc_eq_integral_Ioc,
    integral_Ioc_eq_integral_Ioo]
  simp only [side_eq,sector_eq,f]
  rfl

theorem square_limit {s r : ℝ} (hs : 0<s) (hr : 0<r) :
    Tendsto (fun n : ℕ => (n:ℝ)^(1/2:ℝ) *
      (s^2+4*s*r+π*r^2-(CoverageLaw.expected (CoverageLaw.centerLaw (square s)) n r).toReal))
      atTop (𝓝 (2*Real.sqrt 2*r*s*(Real.Gamma (3/4))^2)) := by
  have hv : volume (square s) ≠ 0 ∧ volume (square s) ≠ ∞ := by rw [area hs.le]; simp [hs]
  have hi := CoverageConvex.interior_negligible (convex_square s) hv.1 hv.2 (measurable_square s) hr
    (fun _ hx _ hy => diameter hx hy) (1/2:ℝ)
  have h := hi.add (((side_layer hs hr).add (corner_layer hs hr)).const_mul 4)
  rw [zero_add,zero_add,CoverageSquareGamma.square_constant s r hs hr] at h
  apply h.congr
  intro n
  rw [square_deficit hs hr]
  dsimp only [fraction]
  ring

end CoverageSquareAnswer

namespace CoverageRegularPolygon
open Set MeasureTheory Real Metric Filter
open scoped Topology ENNReal
open CoveragePolygon
noncomputable section





def up (a : ℝ) : ℂ := ⟨-sin a, cos a⟩
def down (a : ℝ) : ℂ := ⟨-sin a,-cos a⟩

theorem direction_eq (t : ℝ) : direction t = (cos t : ℂ)+(sin t : ℂ)*Complex.I := by
  apply Complex.ext <;> simp only [direction,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,sub_zero,add_zero,zero_add]

theorem measurable_direction : Measurable direction := by
  have he : direction = fun t => (cos t : ℂ)+(sin t : ℂ)*Complex.I := funext direction_eq
  rw [he]
  fun_prop

private theorem norm_direction (t : ℝ) : ‖direction t‖=1 := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  simp [direction,Real.cos_sq_add_sin_sq]

private theorem norms (a : ℝ) : ‖up a‖=1 ∧ ‖down a‖=1 := by
  simp [Complex.norm_eq_sqrt_sq_add_sq,up,down,Real.sin_sq_add_cos_sq]

private theorem angles {k : ℕ} (hk : 3≤k) :
    0<angle k ∧ angle k < π/2 ∧ (k:ℝ)*angle k=π := by
  have h : (2:ℝ)<k := by exact_mod_cast (show 2<k by omega)
  have hn : (0:ℝ)<k := by linarith
  refine ⟨div_pos pi_pos hn, ?_, ?_⟩
  · dsimp [angle]
    rw [div_lt_div_iff₀ hn (by norm_num)]
    nlinarith [mul_pos pi_pos (sub_pos.mpr h)]
  · dsimp [angle]; field_simp

private theorem signs {a : ℝ} (hp : 0<a) (hl : a<π/2) : 0<sin a ∧ 0<cos a :=
  ⟨sin_pos_of_pos_of_lt_pi hp (by linarith [pi_pos]), cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hl⟩⟩

private theorem in_wedge_for_vertex {R a t : ℝ} (hR : 0<R) (ha : 0<a) (hu : a<π/2)
    (ht : a≤t) (ht' : t+a ≤ π) :
    ∃ z ∈ cone, R • direction (2*t) = (R:ℂ) + chart (up a) (down a) z := by
  obtain ⟨hs,hc⟩ := signs ha hu
  let A := R*sin t * sin (t+a)/(sin a*cos a)
  let B := R*sin t * sin (t-a)/(sin a*cos a)
  have ht0 : 0≤ sin t := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hu0 : 0≤ sin (t+a) := sin_nonneg_of_nonneg_of_le_pi (by linarith) ht'
  have hd0 : 0≤ sin (t-a) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  refine ⟨⟨A,B⟩,⟨by dsimp [A]; positivity,by dsimp [B]; positivity⟩,?_⟩
  apply Complex.ext
  · simp only [direction,up,down,chart_apply,Complex.add_re,Complex.ofReal_re,Complex.smul_re,smul_eq_mul]
    dsimp [A,B]
    rw [cos_two_mul,sin_add,sin_sub]
    field_simp
    linear_combination 2*(cos a)*(Real.sin_sq_add_cos_sq t)
  · simp only [direction,up,down,chart_apply,Complex.add_im,Complex.ofReal_im,zero_add,Complex.smul_im,smul_eq_mul]
    dsimp [A,B]
    rw [sin_two_mul,sin_add,sin_sub]
    field_simp
    ring

private theorem convex_cone : Convex ℝ cone := by
  intro x hx y hy a b ha hb _
  constructor
  · simp only [Complex.add_re,Complex.smul_re,smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1)
  · simp only [Complex.add_im,Complex.smul_im,smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)

theorem wedge {k : ℕ} {R : ℝ} (hk : 3≤k) (hR : 0<R) :
    ∀ y ∈ polygon k R, ∃ z ∈ cone, y=(R:ℂ)+chart (up (angle k)) (down (angle k)) z := by
  let a := angle k
  obtain ⟨ha,hl,hkπ⟩ := angles hk
  let S := (fun z : ℂ => (R:ℂ)+z) '' (chart (up a) (down a) '' cone)
  have hsub : polygon k R ⊆ S := by
    apply convexHull_min _ ((convex_cone.linear_image _).translate (R:ℂ))
    rintro _ ⟨j,rfl⟩
    by_cases h : (j:ℕ)=0
    · refine ⟨0,⟨0,⟨le_rfl,le_rfl⟩,map_zero _⟩,?_⟩
      simp [vertex,direction,h,Complex.ext_iff]
    · have h1 : (1:ℝ)≤(j:ℕ) := by exact_mod_cast (show 1≤(j:ℕ) by omega)
      have h2 : (j:ℝ)+1≤k := by exact_mod_cast j.isLt
      have H := in_wedge_for_vertex hR ha hl (t := (j:ℝ)*angle k)
        (by nlinarith [mul_le_mul_of_nonneg_right h1 ha.le])
        (by nlinarith [mul_le_mul_of_nonneg_right h2 ha.le])
      obtain ⟨z,hz,heq⟩ := H
      exact ⟨_,⟨z,hz,rfl⟩,heq.symm⟩
  intro y hy
  obtain ⟨u,⟨z,hz,rfl⟩,rfl⟩ := hsub hy
  exact ⟨z,hz,rfl⟩

theorem distinguished {k : ℕ} (hk : 3≤k) (R : ℝ) : (R:ℂ) ∈ polygon k R := by
  apply subset_convexHull ℝ _
  refine ⟨⟨0,by omega⟩,?_⟩
  simp [vertex,direction,Complex.ext_iff]

theorem adjacent {k : ℕ} (hk : 3≤k) (R : ℝ) :
    let a := angle k
    let L : ℝ := 2*R*sin a
    (R:ℂ)+L • up a ∈ polygon k R ∧ (R:ℂ)+L • down a ∈ polygon k R := by
  let a := angle k
  have ha := (angles hk).2.2
  constructor
  · apply subset_convexHull ℝ _
    refine ⟨⟨1, by omega⟩,?_⟩
    apply Complex.ext <;>
      simp [vertex,up,direction,Real.cos_two_mul,Real.sin_two_mul] <;>
      simp only [← Complex.ofReal_sin,Complex.ofReal_re] <;>
      nlinarith [congrArg (fun x => R*x) (Real.sin_sq_add_cos_sq (angle k))]
  · apply subset_convexHull ℝ _
    refine ⟨⟨k-1, by omega⟩,?_⟩
    have hj : (↑(k-1):ℝ)*angle k=π-angle k := by
      rw [Nat.cast_sub (by omega : 1≤k),Nat.cast_one,sub_mul,ha,one_mul]
    have hexp : 2*((↑(k-1):ℝ)*angle k)=2*π-2*angle k := by rw [hj]; ring
    apply Complex.ext <;>
      simp [vertex,down,direction,hexp,Real.cos_sub,Real.sin_sub,
        Real.cos_two_mul,Real.sin_two_mul] <;>
      simp only [← Complex.ofReal_sin,Complex.ofReal_re] <;>
      nlinarith [congrArg (fun x => R*x) (Real.sin_sq_add_cos_sq (angle k))]

private theorem angular_signs {k : ℕ} (hk : 3≤k) {θ : ℝ} (hθ : θ ∈ Ioo (-(angle k)) (angle k)) :
    0<sin (angle k-θ) ∧ 0<sin (angle k+θ) ∧ 0<sin (2*angle k) := by
  obtain ⟨ha,hu,_⟩ := angles hk
  exact ⟨sin_pos_of_pos_of_lt_pi (by linarith [hθ.2]) (by linarith [hθ.1]),
    sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2]),
    sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)⟩

theorem vertex_area {k : ℕ} {R r θ : ℝ} (hk : 3≤k) (hR : 0<R) (hr : 0<r)
    (hθ : θ ∈ Ioo (-(angle k)) (angle k)) :
    Tendsto (fun δ : ℝ => volume.real (closedBall ((R:ℂ)+(r-δ) • direction θ) r ∩ polygon k R)/δ^2)
      (𝓝[>] 0) (𝓝 (sin (2*angle k)/(2*sin (angle k-θ)*sin (angle k+θ)))) := by
  let a := angle k
  obtain ⟨ha,hl,_⟩ := angles hk
  obtain ⟨h1,h2,_⟩ := angular_signs hk hθ
  obtain ⟨h3,h4⟩ := norms a
  have hd : |(up a).re*(down a).im-(down a).re*(up a).im| = sin (2*a) := by
    obtain ⟨hsp : 0 < sin a,hcp : 0 < cos a⟩ := signs ha hl
    simp only [up,down,neg_mul, mul_neg,neg_neg, sub_neg_eq_add]
    rw [sin_two_mul,abs_of_nonneg (by positivity)]
    ring
  have h := vertex_area_of_convex (S := polygon k R) (v := (R:ℂ)) (e := up a) (f := down a)
    (u := direction θ) (b := sin (a-θ)) (c := sin (a+θ)) h3 h4 (norm_direction θ) h1 h2
    (by simp [dot,direction,up,sin_sub]; ring) (by simp [dot,direction,down,sin_add]; ring)
    hr (L := 2*R*sin a) (mul_pos (mul_pos two_pos hR) (signs ha hl).1)
    (wedge hk hR) (convex_convexHull ..) (distinguished hk R) (adjacent hk R).1 (adjacent hk R).2
  simpa only [hd] using h

theorem compact (k : ℕ) (R : ℝ) : IsCompact (polygon k R) :=
  (Set.finite_range (vertex k R)).isCompact_convexHull ℝ

theorem in_disk (k : ℕ) {R : ℝ} (hR : 0≤R) : polygon k R ⊆ closedBall (0:ℂ) R := by
  refine convexHull_min ?_ (convex_closedBall ..)
  rintro _ ⟨j,rfl⟩
  simp [vertex,mem_closedBall,dist_zero_right,norm_direction,abs_of_nonneg hR]

theorem diameter (k : ℕ) {R : ℝ} (hR : 0≤R) {x y : ℂ} (hx : x ∈ polygon k R)
    (hy : y ∈ polygon k R) : dist x y ≤ 2*R := by
  have h := dist_triangle x 0 y
  have h1 := in_disk k hR hx
  have h2 := in_disk k hR hy
  rw [mem_closedBall] at h1 h2
  rw [dist_comm 0 y] at h
  linarith

theorem volume_bounds {k : ℕ} {R : ℝ} (hk : 3≤k) (hR : 0<R) :
    volume (polygon k R) ≠ 0 ∧ volume (polygon k R) ≠ ∞ := by
  refine ⟨?_,(compact k R).measure_lt_top.ne⟩
  intro h
  have hθ : (0:ℝ) ∈ Ioo (-(angle k)) (angle k) := ⟨neg_lt_zero.mpr (angles hk).1,(angles hk).1⟩
  have lim := vertex_area hk hR (r:=1) zero_lt_one hθ
  have hzero (δ : ℝ) : volume.real (closedBall ((R:ℂ)+(1-δ) • direction 0) 1 ∩ polygon k R) = 0 := by
    simp [measureReal_def,measure_mono_null inter_subset_right h]
  simp only [hzero,zero_div] at lim
  have bad := tendsto_nhds_unique lim (tendsto_const_nhds (x:=0))
  have p := angular_signs hk hθ
  exact (ne_of_gt (div_pos p.2.2 (mul_pos (mul_pos two_pos p.1) p.2.1))) bad

def leading (k : ℕ) (R θ : ℝ) : ℝ :=
  sin (2*angle k)/(2*sin (angle k-θ)*sin (angle k+θ)*volume.real (polygon k R))

def fraction (k : ℕ) (R r θ δ : ℝ) : ℝ :=
  (CoverageLaw.overlap (polygon k R) r ((R:ℂ)+(r-δ) • direction θ)).toReal

theorem vertex_cap {k : ℕ} {R r θ : ℝ} (hk : 3≤k) (hR : 0<R) (hr : 0<r)
    (hθ : θ ∈ Ioo (-(angle k)) (angle k)) :
    CoverageAsymptotic.CapAt 2 (some (leading k R θ)) (fraction k R r θ) := by
  obtain ⟨h1,h2,h3⟩ := angular_signs hk hθ
  obtain ⟨hs,ht⟩ := volume_bounds hk hR
  have hA : 0<volume.real (polygon k R) := ENNReal.toReal_pos hs ht
  refine ⟨div_pos h3 (by positivity),?_⟩
  have H := (vertex_area hk hR hr hθ).div_const (volume.real (polygon k R))
  convert H using 1
  · funext δ
    simp only [fraction,CoverageLaw.overlap,ENNReal.toReal_div,Real.rpow_two,measureReal_def]
    exact div_right_comm ..
  · dsimp only [leading]; ring

theorem corner_layer_window {k : ℕ} {R r : ℝ} (hk : 3≤k) (hR : 0<R) (hr : 0<r) {lo hi : ℝ}
    (hlo : -(angle k)≤lo) (hhi : hi≤angle k) :
    Tendsto (fun n : ℕ => (n:ℝ)^(1/2:ℝ) * ∫ θ in Ioo lo hi,
        ∫ δ in Ioc 0 r, (r-δ)*(1-fraction k R r θ δ)^n) atTop
      (𝓝 (∫ θ in Ioo lo hi, r*CoverageAsymptotic.coefficient 2 (some (leading k R θ)))) := by
  let μ := (volume : Measure ℝ).restrict (Ioo lo hi)
  let c := 1/(max (2*R) r)^2
  obtain ⟨hs,ht⟩ := volume_bounds hk hR
  have hc : 0<c := by dsimp [c]; have := hr.trans_le (le_max_right (2*R) r); positivity
  have dmeas := measurable_direction
  have mpoint : Measurable (fun p : ℝ×ℝ => (R:ℂ)+(r-p.2) • direction p.1) :=
    measurable_const.add ((measurable_const.sub measurable_snd).smul (dmeas.comp measurable_fst))
  have mf : Measurable (Function.uncurry (fraction k R r)) :=
    (CoveragePlane.measurable_overlap (polygon k R) r hs ht).ennreal_toReal.comp mpoint
  have low (θ δ : ℝ) (hd : δ ∈ Ioc 0 r) : c*δ^(2:ℝ) ≤ fraction k R r θ δ := by
    rw [Real.rpow_two]
    apply CoverageConvex.uniform_lower (convex_convexHull ..) hs ht (distinguished hk R) hr
      (fun y hy => diameter k hR.le (distinguished hk R) hy) ⟨hd.1.le,hd.2⟩
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,norm_direction,mul_one,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hd.2)]
  have hJ : Tendsto (fun δ : ℝ => r-δ) (𝓝[>] 0) (𝓝 r) := by
    have h : Tendsto (fun δ : ℝ => r-δ) (𝓝[>] 0) (𝓝 (r-(0:ℝ))) := (continuous_const.sub continuous_id).continuousWithinAt
    simpa only [sub_zero] using h
  let _ : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have he : ∀ᵐ θ : ℝ ∂μ, θ ∈ Ioo lo hi := ae_restrict_mem measurableSet_Ioo
  exact CoverageAsymptotic.boundary μ (fraction k R r) (fun _ δ => r-δ) (fun θ => some (leading k R θ))
    (fun _ => r) (by norm_num) hr hc hr.le mf (measurable_const.sub measurable_snd)
    (Eventually.of_forall fun _ _ _ => CoverageConvex.fraction_le_one hs ht r _)
    (Eventually.of_forall fun θ δ hd => low θ δ hd)
    (Eventually.of_forall fun _ δ hd => by rw [abs_of_nonneg (sub_nonneg.mpr hd.2)]; linarith [hd.1])
    (he.mono fun θ hh => vertex_cap hk hR hr ⟨hlo.trans_lt hh.1,hh.2.trans_le hhi⟩) (Eventually.of_forall fun _ => hJ)

theorem corner_layer {k : ℕ} {R r : ℝ} (hk : 3≤k) (hR : 0<R) (hr : 0<r) :
    Tendsto (fun n : ℕ => (n:ℝ)^(1/2:ℝ) * ∫ θ in Ioo (-(angle k)) (angle k),
        ∫ δ in Ioc 0 r, (r-δ)*(1-fraction k R r θ δ)^n) atTop
      (𝓝 (∫ θ in Ioo (-(angle k)) (angle k), r*CoverageAsymptotic.coefficient 2 (some (leading k R θ)))) := corner_layer_window hk hR hr le_rfl le_rfl

def sectorWindow (R r lo hi : ℝ) : Set ℂ :=
  {z | (‖z-(R:ℂ)‖, (z-(R:ℂ)).arg) ∈ Ioc 0 r ×ˢ Ioo lo hi}

theorem window_meas (R r lo hi : ℝ) : MeasurableSet (sectorWindow R r lo hi) :=
  (measurableSet_Ioc.prod measurableSet_Ioo).preimage
    ((measurable_norm.comp (measurable_id.sub measurable_const)).prodMk
      (Complex.measurable_arg.comp (measurable_id.sub measurable_const)))

theorem window_integral (R : ℝ) {r B lo hi : ℝ} (hr : 0≤r) (hlo : -π≤lo) (hhi : hi≤π)
    (F : ℂ → ℝ) (mf : Measurable F) (hb : ∀ z, |F z| ≤ B) :
    (∫ z in sectorWindow R r lo hi, F z) = ∫ θ in Ioo lo hi,
      ∫ δ in Ioc 0 r, (r-δ)*F ((R:ℂ)+(r-δ) • direction θ) := by
  classical
  let P : Set (ℝ×ℝ) := Ioc 0 r ×ˢ Ioo lo hi
  let G (p : ℝ×ℝ) := p.1*F ((R:ℂ)+Complex.polarCoord.symm p)
  have hP : MeasurableSet P := measurableSet_Ioc.prod measurableSet_Ioo
  have hs : P ⊆ polarCoord.target := by
    rintro p ⟨hp,ht⟩
    exact ⟨hp.1,hlo.trans_lt ht.1,ht.2.trans_le hhi⟩
  have first : (∫ z in sectorWindow R r lo hi, F z) = ∫ p in P, G p := by
    calc
      _ = ∫ w : ℂ, (sectorWindow R r lo hi).indicator F ((R:ℂ)+w) := by
        rw [integral_add_left_eq_self,integral_indicator (window_meas ..)]
      _ = ∫ p in polarCoord.target, p.1 • (sectorWindow R r lo hi).indicator F ((R:ℂ)+Complex.polarCoord.symm p) :=
        (Complex.integral_comp_polarCoord_symm _).symm
      _ = ∫ p in polarCoord.target, P.indicator G p := by
        apply setIntegral_congr_fun polarCoord.open_target.measurableSet
        intro p hp
        change p.1 • (sectorWindow R r lo hi).indicator F ((R:ℂ)+Complex.polarCoord.symm p) = P.indicator G p
        have he : (R:ℂ)+Complex.polarCoord.symm p ∈ sectorWindow R r lo hi ↔ p∈P := by
          change (‖(R:ℂ)+Complex.polarCoord.symm p-R‖, ((R:ℂ)+Complex.polarCoord.symm p-R).arg) ∈ P ↔ _
          rw [add_sub_cancel_left, ← Complex.polarCoord_apply, Complex.polarCoord.right_inv hp]
        by_cases hz : p∈P
        · rw [Set.indicator_of_mem (he.mpr hz),Set.indicator_of_mem hz]; rfl
        · rw [Set.indicator_of_notMem (fun h => hz (he.mp h)),Set.indicator_of_notMem hz,smul_zero]
      _ = _ := by rw [setIntegral_indicator hP,inter_eq_right.mpr hs]
  let K (p : ℝ×ℝ) := G p.swap
  have hK : Measurable K := by
    dsimp [K,G]; simp only [Complex.polarCoord_symm_apply]; fun_prop
  have hint : IntegrableOn K (Ioo lo hi ×ˢ Ioc 0 r) (volume.prod volume) := by
    apply IntegrableOn.of_bound (by rw [Measure.prod_prod,Real.volume_Ioo,Real.volume_Ioc]
                                    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      hK.aestronglyMeasurable (r*B)
    filter_upwards [ae_restrict_mem (μ:=volume.prod volume) (measurableSet_Ioo.prod measurableSet_Ioc)] with p hp
    dsimp [K,G]; rw [abs_mul,abs_of_pos hp.2.1]
    exact mul_le_mul hp.2.2 (hb _) (abs_nonneg _) hr
  rw [first]
  change (∫ p in Ioc 0 r ×ˢ Ioo lo hi,G p ∂volume.prod volume) = _
  rw [←setIntegral_prod_swap]
  change (∫ p in Ioo lo hi ×ˢ Ioc 0 r,K p ∂volume.prod volume) = _
  rw [setIntegral_prod K hint]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro θ _
  let g (ρ : ℝ) := ρ*F ((R:ℂ) + ρ • direction θ)
  change (∫ ρ in Ioc 0 r, K (θ,ρ)) = ∫ δ in Ioc 0 r,g (r-δ)
  have heq (ρ : ℝ) : K (θ,ρ)=g ρ := by
    change ρ*F ((R:ℂ)+Complex.polarCoord.symm (ρ,θ)) = ρ*F ((R:ℂ)+ρ • direction θ)
    rw [Complex.polarCoord_symm_apply,direction_eq,Complex.real_smul]
  simp_rw [heq]
  rw [←intervalIntegral.integral_of_le hr,←intervalIntegral.integral_of_le hr]
  simpa only [sub_self,sub_zero] using (intervalIntegral.integral_comp_sub_left (a:=0) (b:=r) (f:=g) r).symm

def sector (k : ℕ) (R r : ℝ) : Set ℂ := sectorWindow R r (-(angle k)) (angle k)

theorem sector_meas (k : ℕ) (R r : ℝ) : MeasurableSet (sector k R r) := window_meas ..

theorem sector_integral {k : ℕ} (hk : 3≤k) (R : ℝ) {r B : ℝ} (hr : 0≤r)
    (F : ℂ → ℝ) (mf : Measurable F) (hb : ∀ z, |F z| ≤ B) :
    (∫ z in sector k R r, F z) = ∫ θ in Ioo (-(angle k)) (angle k),
      ∫ δ in Ioc 0 r, (r-δ)*F ((R:ℂ)+(r-δ) • direction θ) := by
  apply window_integral R hr _ _ F mf hb <;> linarith [(angles hk).2.1,pi_pos]

theorem physical_window_limit {k : ℕ} {R r : ℝ} (hk : 3≤k) (hR : 0<R) (hr : 0<r) {lo hi : ℝ}
    (hlo : -(angle k)≤lo) (hhi : hi≤angle k) :
    Tendsto (fun n : ℕ => (n:ℝ)^(1/2:ℝ) * ∫ z in sectorWindow R r lo hi,
      (1-(CoverageLaw.overlap (polygon k R) r z).toReal)^n) atTop
      (𝓝 (∫ θ in Ioo lo hi, r*CoverageAsymptotic.coefficient 2 (some (leading k R θ)))) := by
  obtain ⟨hs,ht⟩ := volume_bounds hk hR
  apply (corner_layer_window hk hR hr hlo hhi).congr
  intro n
  congr 1
  symm
  apply window_integral R hr.le (by linarith [(angles hk).2.1,pi_pos]) (by linarith [(angles hk).2.1,pi_pos]) _ ((measurable_const.sub
    (CoveragePlane.measurable_overlap _ r hs ht).ennreal_toReal).pow_const n) (B:=1)
  intro z
  change |(1-(CoverageLaw.overlap (polygon k R) r z).toReal)^n| ≤ 1
  rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr (CoverageConvex.fraction_le_one hs ht r z)) _)]
  exact pow_le_one₀ (sub_nonneg.mpr (CoverageConvex.fraction_le_one hs ht r z)) (by
    linarith [ENNReal.toReal_nonneg (a:=CoverageLaw.overlap (polygon k R) r z)])

theorem physical_corner_limit {k : ℕ} {R r : ℝ} (hk : 3≤k) (hR : 0<R) (hr : 0<r) :
    Tendsto (fun n : ℕ => (n:ℝ)^(1/2:ℝ) * ∫ z in sector k R r,
      (1-(CoverageLaw.overlap (polygon k R) r z).toReal)^n) atTop
      (𝓝 (∫ θ in Ioo (-(angle k)) (angle k), r*CoverageAsymptotic.coefficient 2 (some (leading k R θ)))) := physical_window_limit hk hR hr le_rfl le_rfl

theorem window_constant {k : ℕ} {R : ℝ} (hk : 3≤k) (hR : 0<R) (r : ℝ) {lo hi : ℝ}
    (hlo : -(angle k)≤lo) (hhi : hi≤angle k) :
    (∫ θ in Ioo lo hi, r*CoverageAsymptotic.coefficient 2 (some (leading k R θ))) =
    (r*sqrt π/2) * ∫ θ in Ioo lo hi,
      sqrt (2 * volume.real (polygon k R) * (sin (angle k)^2-sin θ^2) /sin (2*angle k)) := by
  obtain ⟨hs,ht⟩ := volume_bounds hk hR
  have hA : 0<volume.real (polygon k R) := ENNReal.toReal_pos hs ht
  have hΓ : Gamma (1/2+1) = sqrt π/2 := by
    rw [Gamma_add_one (by norm_num : (1/2:ℝ)≠0),Gamma_one_half_eq]
    ring
  rw [←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro θ hθ
  obtain ⟨hs₁,hs₂,hs₃⟩ := angular_signs hk (show θ∈Ioo (-(angle k)) (angle k) from ⟨hlo.trans_lt hθ.1,hθ.2.trans_le hhi⟩)
  let a := angle k
  let U := 2*volume.real (polygon k R)*sin (a-θ)*sin (a+θ)/sin (2*a)
  have hU : 0<U := by dsimp [U,a]; positivity
  have hl : leading k R θ = 1/U := by dsimp [leading,U,a]; field_simp
  have htrig : sin (a-θ)*sin (a+θ) = sin a^2-sin θ^2 := by
    rw [sin_add,sin_sub]
    linear_combination (sin a)^2 * (Real.sin_sq_add_cos_sq θ) - (sin θ)^2 * (Real.sin_sq_add_cos_sq a)
  simp only [CoverageAsymptotic.coefficient,hl,hΓ]
  rw [one_div,inv_rpow hU.le,←rpow_neg hU.le,show -(-1/2:ℝ)=1/2 by norm_num,←sqrt_eq_rpow]
  dsimp only [U]
  rw [mul_assoc (2*volume.real (polygon k R)),htrig]
  ring

theorem angular_constant {k : ℕ} {R : ℝ} (hk : 3≤k) (hR : 0<R) (r : ℝ) :
    (∫ θ in Ioo (-(angle k)) (angle k), r*CoverageAsymptotic.coefficient 2 (some (leading k R θ))) =
    (r*sqrt π/2) * ∫ θ in Ioo (-(angle k)) (angle k),
      sqrt (2 * volume.real (polygon k R) * (sin (angle k)^2-sin θ^2) /sin (2*angle k)) :=
  window_constant hk hR r le_rfl le_rfl

theorem half_triangle_area {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    volume.real {z : ℂ | z.re≤a ∧ z.im<0 ∧ 0<b*z.re+a*z.im} = a*b/2 := by
  classical
  let T : Set (ℝ×ℝ) := {z | z.1≤a ∧ z.2<0 ∧ 0<b*z.1+a*z.2}
  have mT : MeasurableSet T := (measurableSet_le measurable_fst measurable_const).inter
    ((measurableSet_lt measurable_snd measurable_const).inter (measurableSet_lt measurable_const
      ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd))))
  have fiber (x : ℝ) : Prod.mk x ⁻¹' T = if x∈Ioc 0 a then Ioo (-(b*x)/a) 0 else ∅ := by
    by_cases hx : x∈Ioc 0 a
    · rw [if_pos hx]; ext y
      change (x≤a ∧ y<0 ∧ 0<b*x+a*y) ↔ (-(b*x)/a<y ∧ y<0)
      rw [div_lt_iff₀ ha]
      constructor
      · rintro ⟨_,hy,h⟩; exact ⟨by linarith,hy⟩
      · rintro ⟨h,hy⟩; exact ⟨hx.2,hy,by linarith⟩
    · rw [if_neg hx]; apply eq_empty_iff_forall_notMem.mpr
      rintro y ⟨h₁,h₂,h₃⟩
      apply hx
      refine ⟨?_,h₁⟩
      have : 0<b*x := by linarith [mul_neg_of_pos_of_neg ha h₂]
      exact pos_of_mul_pos_right this hb.le
  have eq (x : ℝ) : volume (Prod.mk x ⁻¹' T) = (Ioc 0 a).indicator (fun x => ENNReal.ofReal (b*x/a)) x := by
    rw [fiber]; split_ifs with hx <;> simp [hx,Real.volume_Ioo,neg_div]
  change (volume (Complex.measurableEquivRealProd ⁻¹' T)).toReal = _
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage mT.nullMeasurableSet]
  change (volume.prod volume T).toReal = _
  rw [Measure.prod_apply mT]
  simp_rw [eq]
  have hI : IntegrableOn (fun x : ℝ => b*x/a) (Ioc 0 a) :=
    ((by fun_prop : Continuous (fun x : ℝ => b*x/a)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hpos : 0 ≤ᵐ[volume.restrict (Ioc 0 a)] fun x : ℝ => b*x/a := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
    exact div_nonneg (mul_nonneg hb.le hx.1.le) ha.le
  rw [lintegral_indicator measurableSet_Ioc,←ofReal_integral_eq_lintegral_ofReal hI hpos,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hpos),←intervalIntegral.integral_of_le ha.le,
    intervalIntegral.integral_div,intervalIntegral.integral_const_mul,integral_id]
  field_simp
  ring

end
end CoverageRegularPolygon

namespace CoverageRegularPartition
open Set MeasureTheory Metric Filter Real
open scoped ENNReal Topology Pointwise

def parallel (S : Set ℂ) (r : ℝ) : Set ℂ := {z | ∃ w ∈ S, dist z w ≤ r}
def wedge (a b : ℝ) : Set ℂ := {z | z.im < 0 ∧ 0 < b*z.re+a*z.im}
def strip (a b r : ℝ) : Set ℂ := {z | a<z.re ∧ z.re≤a+r ∧ -b≤z.im ∧ z.im<0}
def corner (a b r : ℝ) : Set ℂ :=
  {z | z.im < -b ∧ 0<b*z.re+a*z.im ∧ dist z (⟨a,-b⟩ : ℂ) ≤ r}

theorem triangle_in {S : Set ℂ} {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (hcv : Convex ℝ S) (hO : 0∈S) (hV : (⟨a,-b⟩:ℂ) ∈ S) (hM : (⟨a,0⟩:ℂ) ∈ S)
    {z : ℂ} (hx : z.re≤a) (hy : z.im≤0) (hz : 0≤b*z.re+a*z.im) : z∈S := by
  let w : Fin 3 → ℝ := ![1-z.re/a,-z.im/b,z.re/a+z.im/b]
  let q : Fin 3 → ℂ := ![0,⟨a,-b⟩,⟨a,0⟩]
  have hn (i : Fin 3) (_ : i∈(Finset.univ : Finset (Fin 3))) : 0 ≤ w i := by
    fin_cases i
    · exact sub_nonneg.mpr ((div_le_one ha).mpr hx)
    · exact div_nonneg (neg_nonneg.mpr hy) hb.le
    · change 0≤ z.re/a+z.im/b
      rw [div_add_div _ _ ha.ne' hb.ne']
      apply div_nonneg _ (mul_nonneg ha.le hb.le)
      linarith
  have hw : ∑ i,w i = 1 := by simp [w, Fin.sum_univ_succ]; ring
  have hm (i : Fin 3) (_ : i∈(Finset.univ : Finset (Fin 3))) : q i∈S := by
    fin_cases i <;> first | exact hO | exact hV | exact hM
  convert hcv.sum_mem hn hw hm using 1
  apply Complex.ext <;> simp [w,q,Fin.sum_univ_succ,Complex.real_smul,Complex.mul_re,Complex.mul_im] <;>
    (field_simp <;> try ring)

private theorem corner_nearest {S : Set ℂ} {a b : ℝ} (hb : 0<b)
    (hside : ∀ w∈S,w.re≤a) (hrad : ∀ w∈S,a*(w.re-a)-b*(w.im+b)≤0)
    {z w : ℂ} (hy : z.im < -b) (hxy : 0 ≤ b*z.re+a*z.im) (hw : w∈S) :
    dist z (⟨a,-b⟩:ℂ) ≤ dist z w := by
  have h1 := mul_nonpos_of_nonneg_of_nonpos hxy (sub_nonpos.mpr (hside w hw))
  have h2 := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ -(z.im+b)) (hrad w hw)
  have hd : (z.re-a)*(w.re-a)+(z.im+b)*(w.im+b) ≤ 0 := by
    have hbb : b*((z.re-a)*(w.re-a)+(z.im+b)*(w.im+b)) ≤ 0 := by nlinarith only [h1,h2]
    exact nonpos_of_mul_nonpos_right hbb hb
  rw [dist_eq_norm,dist_eq_norm,←sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),Complex.sq_norm,Complex.sq_norm]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  nlinarith only [hd,sq_nonneg (w.re-a),sq_nonneg (w.im+b)]

theorem half_wedge_geometry {S : Set ℂ} {a b r : ℝ} (ha : 0<a) (hb : 0<b)
    (hcv : Convex ℝ S) (hO : 0∈S) (hV : (⟨a,-b⟩:ℂ) ∈ S) (hM : (⟨a,0⟩:ℂ) ∈ S)
    (hside : ∀ w∈S,w.re≤a) (hrad : ∀ w∈S,a*(w.re-a)-b*(w.im+b)≤0) :
    wedge a b ∩ (parallel S r \ S) = strip a b r ∪ corner a b r := by
  ext z
  constructor
  · rintro ⟨⟨hy,hxy⟩,⟨w,hw,hd⟩,hn⟩
    have hx : a<z.re := lt_of_not_ge fun hh => hn (triangle_in ha hb hcv hO hV hM hh hy.le hxy.le)
    by_cases h : -b≤z.im
    · left
      have hdist := (Complex.abs_re_le_norm (z-w)).trans (show ‖z-w‖ ≤r by rwa [←dist_eq_norm])
      have ht := (abs_le.mp hdist).2
      rw [Complex.sub_re] at ht
      exact ⟨hx,by linarith [hside w hw],h,hy⟩
    · right
      exact ⟨lt_of_not_ge h,hxy,(corner_nearest hb hside hrad (lt_of_not_ge h) hxy.le hw).trans hd⟩
  · rintro (hs|hc)
    · obtain ⟨hx0,hx1,hy0,hy1⟩ := hs
      have hxy : 0<b*z.re+a*z.im := by
        nlinarith only [mul_pos hb (sub_pos.mpr hx0),mul_nonneg ha.le (show 0≤z.im+b by linarith)]
      have hq : (⟨a,z.im⟩:ℂ)∈S := triangle_in ha hb hcv hO hV hM le_rfl hy1.le (by
        change 0 ≤ b*a+a*z.im; nlinarith only [mul_nonneg ha.le (show 0≤z.im+b by linarith)])
      refine ⟨⟨hy1,hxy⟩,⟨_,hq,?_⟩,fun h => hx0.not_ge (hside z h)⟩
      have eq : z-(⟨a,z.im⟩:ℂ) = ((z.re-a:ℝ):ℂ) := by apply Complex.ext <;> simp
      rw [dist_eq_norm,eq,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hx0)]
      linarith
    · obtain ⟨hy,hxy,hd⟩ := hc
      have hx : a<z.re := by
        by_contra! h
        nlinarith only [hxy,mul_nonpos_of_nonneg_of_nonpos hb.le (sub_nonpos.mpr h),mul_neg_of_pos_of_neg ha (show z.im+b<0 by linarith)]
      exact ⟨⟨by linarith,hxy⟩,⟨_,hV,hd⟩,fun h => hx.not_ge (hside z h)⟩

noncomputable def phase (t : ℝ) : ℂ := ⟨cos t,sin t⟩

theorem phase_add (a b : ℝ) : phase (a+b) = phase a * phase b := by
  apply Complex.ext
  · simp [phase,Complex.mul_re,cos_add]
  · simp [phase,Complex.mul_im,sin_add];ring

theorem phase_norm (a : ℝ) : ‖phase a‖ = 1 := by
  simp [phase,Complex.norm_eq_sqrt_sq_add_sq,cos_sq_add_sin_sq]

theorem phase_meas : Measurable phase := by
  change Measurable (fun t : ℝ => Complex.measurableEquivRealProd.symm (cos t,sin t))
  exact Complex.measurableEquivRealProd.symm.measurable.comp (measurable_cos.prodMk measurable_sin)

theorem phase_neg (a : ℝ) : phase (-a) = (starRingEnd ℂ) (phase a) := by
  apply Complex.ext <;> simp [phase]

theorem polar_formula (p : ℝ×ℝ) : Complex.polarCoord.symm p = p.1 • phase p.2 := by
  rw [Complex.polarCoord_symm_apply,Complex.real_smul]
  congr 1
  apply Complex.ext <;> simp only [phase,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im] <;> ring

private theorem bounded_rectangle {a b c d B : ℝ} {f : ℝ×ℝ→ℝ} (hm : Measurable f)
    (hb : ∀ x∈Ioo a b ×ˢ Ioc c d,|f x|≤B) :
    IntegrableOn f (Ioo a b ×ˢ Ioc c d) (volume.prod volume) := by
  apply IntegrableOn.of_bound (by rw [Measure.prod_prod,Real.volume_Ioo,Real.volume_Ioc]
                                  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    hm.aestronglyMeasurable B
  filter_upwards [ae_restrict_mem (μ:=volume.prod volume) (measurableSet_Ioo.prod measurableSet_Ioc)] with z hz
  exact hb z hz

theorem polar_rectangle {U : Set ℂ} {a b r B : ℝ} (hr : 0≤r) (hm : MeasurableSet U)
    (ha : -π≤a) (hb : b≤π)
    (hmem : ∀ p ∈ polarCoord.target, Complex.polarCoord.symm p ∈ U ↔
      p∈Ioc 0 r ×ˢ Ioo a b) (f : ℂ→ℝ) (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) :
    ((∫ z in U,f z) = ∫ ρ in Ioc 0 r,∫ θ in Ioo a b, ρ*f (ρ • phase θ)) ∧
    ((∫ z in U,f z) = ∫ θ in Ioo a b,∫ ρ in Ioc 0 r, ρ*f (ρ • phase θ)) := by
  classical
  let P := Ioc 0 r ×ˢ Ioo a b
  let G := fun p : ℝ×ℝ => p.1*f (p.1 • phase p.2)
  have hP : MeasurableSet P := measurableSet_Ioc.prod measurableSet_Ioo
  have hsub : P ⊆ polarCoord.target := fun p hp => ⟨hp.1.1,ha.trans_lt hp.2.1,hp.2.2.trans_le hb⟩
  have first : (∫ z in U,f z) = ∫ p in P,G p := by
    calc
      _ = ∫ z, U.indicator f z := (integral_indicator hm).symm
      _ = ∫ p in polarCoord.target, p.1 • U.indicator f (Complex.polarCoord.symm p) :=
        (Complex.integral_comp_polarCoord_symm _).symm
      _ = ∫ p in polarCoord.target, P.indicator G p := by
        apply setIntegral_congr_fun polarCoord.open_target.measurableSet
        intro p hp; change p.1 • U.indicator f (Complex.polarCoord.symm p) = P.indicator G p
        by_cases hz : p∈P
        · rw [Set.indicator_of_mem ((hmem p hp).mpr hz),Set.indicator_of_mem hz,polar_formula]; rfl
        · rw [Set.indicator_of_notMem (fun h => hz ((hmem p hp).mp h)),Set.indicator_of_notMem hz,smul_zero]
      _ = _ := by rw [setIntegral_indicator hP,inter_eq_right.mpr hsub]
  let K := fun p : ℝ×ℝ => G p.swap
  have hmK : Measurable K := by exact measurable_snd.mul (hf.comp (measurable_snd.smul (phase_meas.comp measurable_fst)))
  have hiK : IntegrableOn K (Ioo a b ×ˢ Ioc 0 r) (volume.prod volume) := by
    apply bounded_rectangle (B:=r*B) hmK
    intro p hp; change |p.2*f _| ≤ _
    rw [abs_mul,abs_of_pos hp.2.1]
    exact mul_le_mul hp.2.2 (hB _) (abs_nonneg _) hr
  have hiG : IntegrableOn G P (volume.prod volume) := by
    rw [IntegrableOn, ←Measure.prod_restrict] at hiK ⊢
    exact integrable_swap_iff.mp hiK
  constructor
  · exact first.trans (setIntegral_prod G hiG)
  · exact first.trans ((setIntegral_prod_swap (μ:=volume) (ν:=volume) (Ioc 0 r) (Ioo a b) G).symm.trans
      (setIntegral_prod K hiK))

theorem angular_halves {k : ℕ} {a : ℝ} (ha : 0<a) (hk : (k:ℝ)*a=π) (f : ℝ→ℝ)
    (hp : Function.Periodic f (2*a)) (he : ∀ t, f (-t)=f t)
    (hi : ∀ x y, IntervalIntegrable f volume x y) :
    (∫ t in Ioo (-π) π,f t) = 2*(k:ℝ)*(∫ t in Ioo (-a) 0,f t) := by
  rw [setIntegral_congr_set (Ioo_ae_eq_Ioc (a:= -π) (b:=π)),setIntegral_congr_set (Ioo_ae_eq_Ioc (a:= -a) (b:=0)),←intervalIntegral.integral_of_le
    (by linarith [pi_pos] : -π≤π), ←intervalIntegral.integral_of_le (by linarith : -a≤0)]
  have H := hp.intervalIntegral_add_zsmul_eq (k:ℤ) (-π) hi
  simp only [zsmul_eq_mul,Int.cast_natCast] at H
  rw [show -π+k*(2*a)=π by linarith [hk],
    hp.intervalIntegral_add_eq (-π) (-a),show -a+2*a=a by ring,
    ←intervalIntegral.integral_add_adjacent_intervals (hi (-a) 0) (hi 0 a)] at H
  have heq : (∫ t in (0:ℝ)..a,f t) = ∫ t in (-a)..0,f t := by
    simpa only [he,neg_zero] using (intervalIntegral.integral_comp_neg (a:=0) (b:=a) f)
  rw [heq] at H
  linarith

theorem wedge_polar {α R : ℝ} (hR:0<R) (ha:0<α) (ha':α<π/2)
    (p : ℝ×ℝ) (hp : p∈polarCoord.target) :
    Complex.polarCoord.symm p ∈ wedge (R*cos α) (R*sin α) ↔ p.2∈Ioo (-α) 0 := by
  have ht₁ : -π<p.2 := hp.2.1
  have ht₂ : p.2<π := hp.2.2
  have hρ : 0<p.1 := hp.1
  rw [polar_formula]
  simp only [wedge,mem_ofPred_eq,Complex.smul_re,Complex.smul_im,smul_eq_mul,phase]
  change (p.1*sin p.2<0 ∧ 0<R*sin α*(p.1*cos p.2)+R*cos α*(p.1*sin p.2)) ↔ _
  rw [show R*sin α*(p.1*cos p.2)+R*cos α*(p.1*sin p.2)=R*p.1*sin (p.2+α) by rw [sin_add];ring,
    mul_pos_iff_of_pos_left (mul_pos hR hρ),show p.1*sin p.2 < 0 ↔ sin p.2 < 0 from ⟨fun h => neg_of_mul_neg_right h hρ.le, mul_neg_of_pos_of_neg hρ⟩]
  constructor
  · rintro ⟨h,h'⟩
    have ht : p.2<0 := lt_of_not_ge fun h₀ => h.not_ge (sin_nonneg_of_nonneg_of_le_pi h₀ ht₂.le)
    refine ⟨?_,ht⟩
    by_contra! hh
    exact h'.not_ge (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith))
  · rintro ⟨h₁,h₂⟩
    exact ⟨sin_neg_of_neg_of_neg_pi_lt h₂ ht₁, sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])⟩

theorem wedge_meas (a b : ℝ) : MeasurableSet (wedge a b) :=
  (measurableSet_lt Complex.measurable_im measurable_const).inter
    (measurableSet_lt measurable_const ((measurable_const.mul Complex.measurable_re).add (measurable_const.mul Complex.measurable_im)))

theorem dihedral_disk {k : ℕ} {α R D B : ℝ} (ha:0<α) (ha':α<π/2) (hk:(k:ℝ)*α=π)
    (hR:0<R) (hD:0≤D) (f : ℂ→ℝ) (hf : Measurable f) (hb : ∀ z, |f z|≤B)
    (hrot : ∀ z, f (phase (2*α)*z)=f z) (href : ∀ z, f ((starRingEnd ℂ) z)=f z) :
    (∫ z in closedBall (0:ℂ) D,f z) = 2*k*(∫ z in wedge (R*cos α) (R*sin α) ∩ closedBall 0 D,f z) := by
  let W := wedge (R*cos α) (R*sin α)
  have hbmem (p:ℝ×ℝ) (hp:p∈polarCoord.target) :
      Complex.polarCoord.symm p ∈ closedBall (0:ℂ) D ↔ p.1∈Ioc 0 D := by
    have hpos : 0<p.1 := hp.1
    simp [Metric.mem_closedBall,abs_of_pos hpos,hpos]
  have H := (polar_rectangle hD measurableSet_closedBall (ha:=(le_rfl : -π ≤ -π)) (hb:=(le_rfl : π ≤ π))
    (fun p hp => by change _ ↔ _ ∧ _; rw [hbmem p hp]; simp [show p.2∈Ioo (-π) π from hp.2])
    f hf hb).1
  have H' := (polar_rectangle hD ((wedge_meas _ _).inter measurableSet_closedBall)
    (show -π≤ -α by linarith [pi_pos]) (show (0:ℝ)≤π from pi_nonneg)
    (fun p hp => by
      change (_ ∧ _) ↔ (_ ∧ _)
      rw [wedge_polar hR ha ha' p hp, hbmem p hp]; exact and_comm) f hf hb).1
  rw [H,H',←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro ρ hρ
  let g := fun t : ℝ => ρ*f (ρ • phase t)
  change (∫ t in Ioo (-π) π,g t) = 2*(k:ℝ)*(∫ t in Ioo (-α) 0,g t)
  apply angular_halves ha hk
  · intro t
    change ρ*f (ρ • phase (t+2*α)) = ρ*f (ρ • phase t)
    rw [phase_add,Complex.real_smul,show (ρ:ℂ)*(phase t*phase (2*α))=phase (2*α)*((ρ:ℂ)*phase t) by ring,hrot];rfl
  · intro t; change ρ*f (ρ • phase (-t)) = ρ*f (ρ • phase t)
    rw [phase_neg,←map_real_smul _ Complex.continuous_conj,href]
  · intro x y
    rw [intervalIntegrable_iff]
    have hg : Measurable g := measurable_const.mul (hf.comp (phase_meas.const_smul ρ))
    apply IntegrableOn.of_bound (by simp only [uIoc,Real.volume_Ioc,ENNReal.ofReal_lt_top]) hg.aestronglyMeasurable (ρ*B)
    apply Eventually.of_forall
    intro t; change |ρ*f _| ≤ _
    rw [abs_mul,abs_of_pos hρ.1]; exact mul_le_mul_of_nonneg_left (hb _) hρ.1.le

theorem strip_meas (a b r : ℝ) : MeasurableSet (strip a b r) :=
  (measurableSet_lt measurable_const Complex.measurable_re).inter
    ((measurableSet_le Complex.measurable_re measurable_const).inter
      ((measurableSet_le measurable_const Complex.measurable_im).inter
        (measurableSet_lt Complex.measurable_im measurable_const)))

theorem corner_meas (a b r : ℝ) : MeasurableSet (corner a b r) :=
  (measurableSet_lt Complex.measurable_im measurable_const).inter
    ((measurableSet_lt measurable_const ((measurable_const.mul Complex.measurable_re).add
      (measurable_const.mul Complex.measurable_im))).inter
      (measurableSet_le (measurable_id.dist measurable_const) measurable_const))

theorem compact_parallel {S : Set ℂ} (hs : IsCompact S) (r:ℝ) : IsCompact (parallel S r) := by
  have heq : parallel S r = S + closedBall 0 r := by
    ext z; constructor
    · rintro ⟨y,hy,hd⟩
      exact ⟨y,hy,z-y,by simpa [Metric.mem_closedBall,dist_eq_norm] using hd,by abel_nf⟩
    · rintro ⟨y,hy,w,hw,rfl⟩
      exact ⟨y,hy,by simpa [Metric.mem_closedBall,dist_eq_norm] using hw⟩
  rw [heq]; exact hs.add (isCompact_closedBall _ _)

theorem true_partition {S : Set ℂ} {k : ℕ} {α R D r B : ℝ}
    (ha:0<α) (ha':α<π/2) (hk:(k:ℝ)*α=π) (hR:0<R) (hr:0≤r) (hD:0≤D)
    (hcompact : IsCompact S) (hdisk : parallel S r ⊆ closedBall 0 D)
    (hrot : ∀ z, phase (2*α)*z ∈ parallel S r \ S ↔ z ∈ parallel S r \ S)
    (href : ∀ z, (starRingEnd ℂ) z ∈ parallel S r \ S ↔ z ∈ parallel S r \ S)
    (hcv : Convex ℝ S) (hO : 0∈S)
    (hV : (⟨R*cos α,-(R*sin α)⟩:ℂ) ∈ S) (hM : (⟨R*cos α,0⟩:ℂ) ∈ S)
    (hside : ∀ w∈S,w.re≤R*cos α)
    (hrad : ∀ w∈S,(R*cos α)*(w.re-R*cos α)-(R*sin α)*(w.im+R*sin α)≤0)
    (f : ℂ→ℝ) (hf : Measurable f) (hb : ∀ z, |f z|≤B)
    (fr : ∀ z, f (phase (2*α)*z)=f z) (ff : ∀ z, f ((starRingEnd ℂ) z)=f z) :
    (∫ z in parallel S r,f z) = (∫ z in S,f z) +
      2*k*((∫ z in strip (R*cos α) (R*sin α) r,f z)+(∫ z in corner (R*cos α) (R*sin α) r,f z)) := by
  classical
  let U := parallel S r
  let E := U \ S
  let W := wedge (R*cos α) (R*sin α)
  have hS : MeasurableSet S := hcompact.isClosed.measurableSet
  have hU := compact_parallel hcompact r
  have hE : MeasurableSet E := hU.isClosed.measurableSet.diff hS
  have hsub : S⊆U := fun z hz => ⟨z,hz,by simpa using hr⟩
  have hi : IntegrableOn f U := IntegrableOn.of_bound hU.measure_lt_top hf.aestronglyMeasurable B (Eventually.of_forall hb)
  have hED : E ⊆ closedBall 0 D := fun z hz => hdisk hz.1
  have hge := half_wedge_geometry (r:=r) (mul_pos hR (cos_pos_of_mem_Ioo ⟨by linarith,ha'⟩))
    (mul_pos hR (sin_pos_of_pos_of_lt_pi ha (by linarith [pi_pos]))) hcv hO hV hM hside hrad
  have heq : W ∩ E = _ := hge
  have hint := dihedral_disk (B:=B) ha ha' hk hR hD (E.indicator f) (hf.indicator hE)
    (fun z => by by_cases h:z∈E <;> simp [h,hb,(abs_nonneg _).trans (hb z)])
    (fun z => by simp only [Set.indicator,E,U,hrot,fr]; split_ifs <;> rfl)
    (fun z => by simp only [Set.indicator,E,U,href,ff]; split_ifs <;> rfl)
  rw [setIntegral_indicator hE,setIntegral_indicator hE,inter_eq_right.mpr hED,
    inter_assoc,inter_eq_right.mpr hED,heq] at hint
  have hunion : strip (R*cos α) (R*sin α) r ∪ corner (R*cos α) (R*sin α) r ⊆ U :=
    hge ▸ fun z hz => hz.2.1
  have hdis : Disjoint (strip (R*cos α) (R*sin α) r) (corner (R*cos α) (R*sin α) r) :=
    Set.disjoint_left.mpr fun _ h h' => h'.1.not_ge h.2.2.1
  rw [setIntegral_union hdis (corner_meas ..) (hi.mono_set (subset_union_left.trans hunion))
    (hi.mono_set (subset_union_right.trans hunion))] at hint
  have hdif := setIntegral_sdiff hS hi hsub
  change (∫ z in E,f z) = (∫ z in U,f z)-(∫ z in S,f z) at hdif
  rw [← hint,hdif]; change (∫ z in U,f z) = _; ring

noncomputable def site (α R : ℝ) (j : ℕ) : ℂ := R • phase ((2*j-1)*α)
noncomputable def aligned (k : ℕ) (α R : ℝ) : Set ℂ :=
  convexHull ℝ (range (fun j : Fin k => site α R j))

theorem phase_pow (t : ℝ) (n : ℕ) : phase t ^ n = phase ((n:ℝ)*t) := by
  induction n with
  | zero => simp [phase,Complex.ext_iff]
  | succ n ih => rw [pow_succ,ih, Nat.cast_succ, add_mul,one_mul,phase_add]

theorem phase_period (x:ℝ) : phase (x+2*π) = phase x := by simp [phase]

theorem site_zero (α R : ℝ) : site α R 0 = ⟨R*cos α,-(R*sin α)⟩ := by
  apply Complex.ext <;> simp [site,phase]

theorem site_one (α R : ℝ) : site α R 1 = ⟨R*cos α,R*sin α⟩ := by
  apply Complex.ext <;> norm_num [site,phase,Complex.smul_re,Complex.smul_im]

theorem site_powers (α R : ℝ) (j : ℕ) : site α R j = site α R 0 * phase (2*α)^j := by
  rw [site,phase_pow,show (2*(j:ℝ)-1)*α = -α + (j:ℝ)*(2*α) by ring,phase_add]
  simp [site,Complex.real_smul,mul_assoc]

theorem site_mod {k : ℕ} {α R : ℝ} (hk:(k:ℝ)*α=π) (j : ℕ) :
    site α R (j % k) = site α R j := by
  rw [site_powers,site_powers (j:=j),←pow_eq_pow_mod j (n:=k)]
  rw [phase_pow,show (k:ℝ)*(2*α)=2*π by linarith,←zero_add (2*π),phase_period]
  simp [phase,Complex.ext_iff]

theorem origin {k : ℕ} {α R : ℝ} (h : 0<k) (ha:0<α) (ha':α<π/2) (hk:(k:ℝ)*α=π) :
    (0:ℂ) ∈ aligned k α R := by
  let ω := phase (2*α)
  have hn : ω ≠ 1 := by
    intro hh
    have hx := congrArg Complex.im hh
    change sin (2*α) = 0 at hx
    linarith [sin_pos_of_pos_of_lt_pi (by linarith : 0<2*α) (by linarith : 2*α<π)]
  have hone : ω^k=1 := by
    rw [show ω=phase (2*α) from rfl,phase_pow,show (k:ℝ)*(2*α)=2*π by linarith]
    simp [phase,Complex.ext_iff]
  have hgeom : ∑ j : Fin k, ω^(j:ℕ)=0 := by
    rw [Fin.sum_univ_eq_sum_range]
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hn)
    rw [geom_sum_mul,hone,sub_self]
  let w : Fin k → ℝ := fun _ => 1/(k:ℝ)
  let q : Fin k → ℂ := fun j => site α R j
  have hw : ∑ i,w i = 1 := by simp [w,ne_of_gt h]
  have hm (i : Fin k) (_ : i ∈ (Finset.univ : Finset (Fin k))) : q i∈aligned k α R :=
    subset_convexHull ℝ _ ⟨i,rfl⟩
  have hh := (convex_convexHull ℝ (range q)).sum_mem (fun i (_:i∈(Finset.univ:Finset (Fin k))) => (by dsimp [w];positivity : 0≤w i)) hw hm
  have hs : ∑ j : Fin k, q j = 0 := by
    calc
      _ = ∑ j : Fin k,site α R 0*ω^(j:ℕ) := Finset.sum_congr rfl (fun j _ => site_powers α R j)
      _ = 0 := by rw [←Finset.mul_sum,hgeom,mul_zero]
  change (0:ℂ)∈convexHull ℝ (range q)
  simpa only [w,←Finset.smul_sum,hs,smul_zero] using hh

theorem side_support {k : ℕ} {α R : ℝ} (hR:0<R) (ha:0<α) (hk:(k:ℝ)*α=π) :
    ∀ z∈aligned k α R,z.re≤R*cos α := by
  apply convexHull_min _ (convex_halfSpace_re_le _)
  rintro _ ⟨j,rfl⟩
  change (site α R j).re ≤ _
  by_cases h:(j:ℕ)=0
  · rw [h,site_zero]
  · have hi1 : 1≤(j:ℝ) := by exact_mod_cast (show 1 ≤ (j:ℕ) by omega)
    have hi2 : (j:ℝ)≤k := by exact_mod_cast j.isLt.le
    have ht : (j:ℝ)*α≤π := hk ▸ mul_le_mul_of_nonneg_right hi2 ha.le
    have hnon := sin_nonneg_of_nonneg_of_le_pi (show 0≤(j:ℝ)*α by positivity) ht
    have hnon' := sin_nonneg_of_nonneg_of_le_pi (show 0≤((j:ℝ)-1)*α by positivity) (by linarith : ((j:ℝ)-1)*α≤π)
    have hid : cos ((2*(j:ℝ)-1)*α)-cos α = -2*sin ((j:ℝ)*α)*sin (((j:ℝ)-1)*α) := by
      rw [cos_sub_cos]; ring_nf
    simp only [site,Complex.smul_re,smul_eq_mul,phase]
    nlinarith only [congrArg (fun v => R*v) hid,mul_nonneg hR.le (mul_nonneg hnon hnon')]

theorem in_radius (k : ℕ) (α : ℝ) {R:ℝ} (hR:0≤R) : aligned k α R ⊆ closedBall 0 R := by
  apply convexHull_min _ (convex_closedBall ..)
  rintro _ ⟨j,rfl⟩
  simp [site,Metric.mem_closedBall,phase_norm,abs_of_nonneg hR]

theorem radial_support (k:ℕ) (α : ℝ) {R:ℝ} (hR:0≤R) :
    ∀ z∈aligned k α R,(R*cos α)*(z.re-R*cos α)-(R*sin α)*(z.im+R*sin α)≤0 := by
  intro z hz
  have h := in_radius k α hR hz
  rw [Metric.mem_closedBall,dist_zero_right,← sq_le_sq₀ (norm_nonneg z) hR,
    Complex.sq_norm,Complex.normSq_apply] at h
  nlinarith only [h,congrArg (fun t:ℝ => R^2*t) (sin_sq_add_cos_sq α),
    sq_nonneg (z.re-R*cos α),sq_nonneg (z.im+R*sin α)]

theorem endpoints {k:ℕ} (hk:2≤k) (α R:ℝ) :
    (⟨R*cos α,-(R*sin α)⟩:ℂ) ∈ aligned k α R ∧ (⟨R*cos α,0⟩:ℂ) ∈ aligned k α R := by
  let S := aligned k α R
  have h0 : site α R 0 ∈ S := subset_convexHull ℝ _ ⟨⟨0,by omega⟩,rfl⟩
  have h1 : site α R 1 ∈ S := subset_convexHull ℝ _ ⟨⟨1,by omega⟩,rfl⟩
  rw [site_zero] at h0
  rw [site_one] at h1
  refine ⟨h0,?_⟩
  have h := (convex_convexHull ℝ _ : Convex ℝ S) h0 h1 (a:=1/2) (b:=1/2) (by norm_num) (by norm_num) (by norm_num)
  have hm : (1/2:ℝ) • (⟨R*cos α,-(R*sin α)⟩:ℂ)+(1/2:ℝ) • (⟨R*cos α,R*sin α⟩:ℂ) = (⟨R*cos α,0⟩:ℂ) := by
    apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul] <;> ring
  rw [hm] at h; exact h

noncomputable def rot (t:ℝ) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  _root_.rotation ⟨phase t,mem_sphere_zero_iff_norm.mpr (phase_norm t)⟩

theorem rot_apply (t:ℝ) (z:ℂ) : rot t z = phase t*z := rfl

private theorem invariant_hull {ι : Type*} [Finite ι] (g : ι → ℂ) (e:ℂ ≃ₗᵢ[ℝ] ℂ)
    (hv : ∀ i, ∃ j,g j=e (g i)) :
    e '' convexHull ℝ (range g) = convexHull ℝ (range g) := by
  have hmaps : e '' range g ⊆ range g := by rintro _ ⟨_,⟨i,rfl⟩,rfl⟩; exact hv i
  have him : e '' range g = range g := eq_of_subset_of_ncard_le hmaps
    (by rw [ncard_image_of_injective _ e.injective]) (finite_range g)
  exact (e.toLinearEquiv.toLinearMap.image_convexHull (range g)).trans (congrArg (convexHull ℝ) him)

theorem rotation_inv {k:ℕ} {α R:ℝ} (h:0<k) (hk:(k:ℝ)*α=π) :
    rot (2*α) '' aligned k α R = aligned k α R := by
  apply invariant_hull
  intro i
  refine ⟨⟨(i.val+1)%k,Nat.mod_lt _ h⟩,?_⟩
  change site α R ((i.val+1)%k)=phase (2*α)*site α R i.val
  rw [site_mod hk,site_powers α R (i.val+1),site_powers α R i.val,pow_succ]
  ring

theorem reflection_inv {k:ℕ} {α R:ℝ} (h:0<k) (hk:(k:ℝ)*α=π) :
    Complex.conjLIE '' aligned k α R = aligned k α R := by
  apply invariant_hull
  intro i
  refine ⟨⟨(k+1-i.val)%k,Nat.mod_lt _ h⟩,?_⟩
  change site α R ((k+1-i.val)%k)=(starRingEnd ℂ) (site α R i.val)
  rw [site_mod hk]
  have hang : (2*(((k+1-i.val:ℕ):ℝ))-1)*α =
      -((2*(i:ℝ)-1)*α)+2*π := by
    rw [Nat.cast_sub (by omega : i.val≤k+1),Nat.cast_add,Nat.cast_one]; linarith only [hk]
  rw [site,hang,phase_period,phase_neg,site,map_real_smul _ Complex.continuous_conj]

private theorem invariant_parallel {S : Set ℂ} (e:ℂ ≃ₗᵢ[ℝ] ℂ) (he : e '' S = S) (r:ℝ) (z:ℂ) :
    e z ∈ parallel S r \ S ↔ z ∈ parallel S r \ S := by
  have mem (w:ℂ) : e w∈S ↔ w∈S := by
    calc
      e w∈S ↔ e w∈ e '' S := by rw [he]
      _ ↔ _ := e.injective.mem_set_image
  have ep : e z ∈ parallel S r ↔ z∈parallel S r := by
    constructor
    · rintro ⟨w,hw,hd⟩
      obtain ⟨v,rfl⟩ := e.surjective w
      exact ⟨v,(mem v).mp hw,by rwa [e.isometry.dist_eq] at hd⟩
    · rintro ⟨v,hv,hd⟩
      exact ⟨e v,(mem v).mpr hv,by rwa [e.isometry.dist_eq]⟩
  exact and_congr ep (not_congr (mem z))

theorem aligned_partition {k:ℕ} {α R r B:ℝ} (h:3≤k) (ha:0<α) (ha':α<π/2)
    (hk:(k:ℝ)*α=π) (hR:0<R) (hr:0≤r)
    (f : ℂ→ℝ) (hf : Measurable f) (hb : ∀ z, |f z|≤B)
    (fr : ∀ z, f (phase (2*α)*z)=f z) (ff : ∀ z, f ((starRingEnd ℂ) z)=f z) :
    (∫ z in parallel (aligned k α R) r,f z) = (∫ z in aligned k α R,f z) +
      2*k*((∫ z in strip (R*cos α) (R*sin α) r,f z)+(∫ z in corner (R*cos α) (R*sin α) r,f z)) := by
  have hpos : 0<k := by omega
  have hs : IsCompact (aligned k α R) := (Set.finite_range _).isCompact_convexHull ℝ
  have hD : parallel (aligned k α R) r ⊆ closedBall 0 (r+R) := by
    rintro z ⟨w,hw,hd⟩
    exact (dist_triangle z w 0).trans (add_le_add hd (in_radius k α hR.le hw))
  exact true_partition ha ha' hk hR hr (by positivity) hs hD
    (invariant_parallel (rot (2*α)) (rotation_inv hpos hk) r)
    (invariant_parallel Complex.conjLIE (reflection_inv hpos hk) r)
    (convex_convexHull ..) (origin hpos ha ha' hk) (endpoints (by omega : 2≤k) α R).1
    (endpoints (by omega : 2≤k) α R).2 (side_support hR ha hk) (radial_support k α hR.le) f hf hb fr ff

noncomputable def physical (k : ℕ) (α R : ℝ) : Set ℂ :=
  convexHull ℝ (range (fun j : Fin k => R • phase (2*((j:ℝ)*α))))

theorem aligned_to_physical (k : ℕ) (α R : ℝ) :
    rot α '' aligned k α R = physical k α R := by
  unfold aligned physical
  rw [show (rot α : ℂ→ℂ) = (rot α).toLinearEquiv.toLinearMap from rfl,LinearMap.image_convexHull]
  congr 1
  rw [←range_comp]
  congr 1
  funext j
  change phase α*(R • phase ((2*(j:ℝ)-1)*α))=R • phase (2*((j:ℝ)*α))
  simp only [Complex.real_smul]
  rw [show phase α*((R:ℂ)*phase ((2*(j:ℝ)-1)*α))=(R:ℂ)*(phase α*phase ((2*(j:ℝ)-1)*α)) by ring,←phase_add]
  congr 2; ring

theorem parallel_image (e : ℂ ≃ₗᵢ[ℝ] ℂ) (S : Set ℂ) (r : ℝ) :
    e '' parallel S r = parallel (e '' S) r := by
  ext z
  constructor
  · rintro ⟨x,⟨w,hw,hd⟩,rfl⟩
    exact ⟨e w,⟨w,hw,rfl⟩,by rwa [e.isometry.dist_eq]⟩
  · rintro ⟨_,⟨w,hw,rfl⟩,hd⟩
    obtain ⟨x,rfl⟩ := e.surjective z
    exact ⟨x,⟨w,hw,by rwa [e.isometry.dist_eq] at hd⟩,rfl⟩

theorem physical_partition {k:ℕ} {α R r B:ℝ} (h:3≤k) (ha:0<α) (ha':α<π/2)
    (hk:(k:ℝ)*α=π) (hR:0<R) (hr:0≤r)
    (f : ℂ→ℝ) (hf : Measurable f) (hb : ∀ z, |f z|≤B)
    (fr : ∀ z, f (phase (2*α)*z)=f z) (ff : ∀ z, f ((starRingEnd ℂ) z)=f z) :
    (∫ z in parallel (physical k α R) r,f z) = (∫ z in physical k α R,f z) +
      2*k*((∫ z in strip (R*cos α) (R*sin α) r,f (rot α z))+(∫ z in corner (R*cos α) (R*sin α) r,f (rot α z))) := by
  let g := fun z => f (rot α z)
  have hfr (z:ℂ) : g (phase (2*α)*z)=g z := by
    change f (phase α*(phase (2*α)*z))=f (phase α*z)
    rw [mul_left_comm,fr]
  have hff (z:ℂ) : g ((starRingEnd ℂ) z)=g z := by
    have heq : phase (2*α)*(starRingEnd ℂ) (phase α*z)=phase α*(starRingEnd ℂ) z := by
      rw [map_mul,←phase_neg,←mul_assoc,←phase_add,show 2*α+ -α=α by ring]
    change f (phase α*(starRingEnd ℂ) z)=f (phase α*z)
    rw [←heq,fr,ff]
  have hh := aligned_partition h ha ha' hk hR hr g (hf.comp (rot α).continuous.measurable)
    (fun z=>hb _) hfr hff
  have hc (S : Set ℂ) : (∫ z in rot α '' S,f z) = ∫ z in S,g z :=
    (rot α).measurePreserving.setIntegral_image_emb (rot α).toHomeomorph.toMeasurableEquiv.measurableEmbedding f S
  have hP := aligned_to_physical k α R
  rw [←hP,←parallel_image,hc,hc]
  exact hh

theorem corner_coordinates {α R r B : ℝ} (hR:0<R) (ha:0<α) (ha':α<π/2) (hr:0≤r)
    (f : ℂ→ℝ) (hf:Measurable f) (hB:∀z,|f z|≤B) :
    (∫ z in corner (R*cos α) (R*sin α) r,f (rot α z)) =
      ∫ θ in Ioo 0 α,∫ δ in Ioc 0 r,(r-δ)*f ((R:ℂ)+(r-δ) • phase θ) := by
  let a := R*cos α
  let b := R*sin α
  let v : ℂ := ⟨a,-b⟩
  let W := wedge a b ∩ closedBall 0 r
  have heq : (fun z : ℂ => v+z) ⁻¹' corner a b r = W := by
    ext z
    change ((v+z).im< -b ∧ 0<b*(v+z).re+a*(v+z).im ∧ dist (v+z) v ≤ r) ↔
      (z.im<0 ∧ 0<b*z.re+a*z.im) ∧ dist z 0≤r
    simp only [Complex.add_im,Complex.add_re,v,dist_eq_norm,add_sub_cancel_left,sub_zero]
    constructor <;> grind
  let g := fun z => f (rot α (v+z))
  have htrans := (measurePreserving_add_left volume v).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft v).measurableEmbedding (fun z => f (rot α z)) (corner a b r)
  change (∫ z in (fun z=>v+z) ⁻¹' corner a b r,g z) = _ at htrans
  rw [heq] at htrans
  have hw (p:ℝ×ℝ) (hp:p∈polarCoord.target) :
      Complex.polarCoord.symm p∈W ↔ p∈Ioc 0 r ×ˢ Ioo (-α) 0 := by
    change (_ ∧ _) ↔ (_ ∧ _)
    rw [wedge_polar hR ha ha' p hp]
    have hh : 0<p.1 := hp.1
    simp [Metric.mem_closedBall,abs_of_pos hh,hh,and_comm]
  have hpol := (polar_rectangle hr ((wedge_meas ..).inter measurableSet_closedBall)
    (show -π≤ -α by linarith [pi_pos]) pi_nonneg hw g
    (hf.comp ((rot α).continuous.measurable.comp (measurable_const.add measurable_id))) (fun p=>hB _)).2
  have hpoint (ρ θ : ℝ) : rot α (v+ρ • phase θ) = (R:ℂ)+ρ • phase (θ+α) := by
    have hV : v=R • phase (-α) := by apply Complex.ext <;> simp [v,a,b,phase]
    rw [rot_apply,hV,mul_add,Complex.real_smul,Complex.real_smul,Complex.real_smul,
      show phase α*((R:ℂ)*phase (-α)) = (R:ℂ)*(phase α*phase (-α)) by ring,
      show phase α*((ρ:ℂ)*phase θ)=(ρ:ℂ)*(phase θ*phase α) by ring,←phase_add,←phase_add]
    rw [add_neg_cancel,show phase 0=1 by simp [phase,Complex.ext_iff],mul_one]
  have radial (θ:ℝ) : (∫ ρ in Ioc 0 r,ρ*g (ρ • phase θ)) =
      ∫ δ in Ioc 0 r,(r-δ)*f ((R:ℂ)+(r-δ) • phase (θ+α)) := by
    let j := fun x:ℝ => x*f ((R:ℂ)+x • phase (θ+α))
    have he (ρ:ℝ) : ρ*g (ρ • phase θ)=j ρ := by simp only [g,j,hpoint]
    simp_rw [he]; rw [←intervalIntegral.integral_of_le hr,←intervalIntegral.integral_of_le hr]
    simpa only [sub_self,sub_zero] using (intervalIntegral.integral_comp_sub_left (a:=0) (b:=r) (f:=j) r).symm
  rw [←htrans,hpol]
  simp_rw [radial]
  let F := fun θ:ℝ => ∫ δ in Ioc 0 r,(r-δ)*f ((R:ℂ)+(r-δ) • phase θ)
  change (∫ θ in Ioo (-α) 0,F (θ+α)) = ∫ θ in Ioo 0 α,F θ
  rw [setIntegral_congr_set (Ioo_ae_eq_Ioc (a:= -α) (b:=0)),setIntegral_congr_set (Ioo_ae_eq_Ioc (a:=0) (b:=α)),
    ←intervalIntegral.integral_of_le (by linarith : -α≤0),←intervalIntegral.integral_of_le ha.le]
  simpa only [neg_add_cancel,zero_add] using intervalIntegral.integral_comp_add_right (a:= -α) (b:=0) F α

theorem side_coordinates (a b α : ℝ) {r B : ℝ} (hr:0≤r) (f : ℂ→ℝ)
    (hf:Measurable f) (hB:∀z,|f z|≤B) :
    (∫ z in strip a b r,f (rot α z)) =
      ∫ y in Ioo (-b) 0,∫ δ in Ioc 0 r,f (rot α (⟨a+r-δ,y⟩:ℂ)) := by
  let E := Complex.measurableEquivRealProd.symm
  let G := fun p : ℝ×ℝ => f (rot α (E p))
  have hp : E ⁻¹' strip a b r = Ioc a (a+r) ×ˢ Ico (-b) 0 := by
    ext p
    change (_ ∧ _ ∧ _ ∧ _) ↔ ((_ ∧ _) ∧ _ ∧ _)
    tauto
  have he := Complex.volume_preserving_equiv_real_prod.symm.setIntegral_preimage_emb
    E.measurableEmbedding (fun z => f (rot α z)) (strip a b r)
  change (∫ p in E ⁻¹' strip a b r,G p ∂volume.prod volume) = _ at he
  have hm : Measurable (fun p:ℝ×ℝ => G p.swap) :=
    hf.comp ((rot α).continuous.measurable.comp (E.measurable.comp measurable_swap))
  have hi : IntegrableOn (fun p:ℝ×ℝ => G p.swap) (Ico (-b) 0 ×ˢ Ioc a (a+r)) (volume.prod volume) :=
    IntegrableOn.of_bound (by rw [Measure.prod_prod,Real.volume_Ico,Real.volume_Ioc]
                              exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      hm.aestronglyMeasurable B (Eventually.of_forall fun p=>hB _)
  rw [hp] at he
  rw [←he, ←setIntegral_prod_swap, setIntegral_prod _ hi,
    setIntegral_congr_set (Ioo_ae_eq_Ioc (a:= -b) (b:=0)),setIntegral_congr_set (Ico_ae_eq_Ioc (a:= -b) (b:=0))]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro y _
  let j := fun x => f (rot α (⟨x,y⟩:ℂ))
  change (∫ x in Ioc a (a+r),j x) = ∫ δ in Ioc 0 r,j (a+r-δ)
  rw [←intervalIntegral.integral_of_le (by linarith : a≤ a+r),←intervalIntegral.integral_of_le hr]
  simpa only [add_sub_cancel_right,sub_zero] using
    (intervalIntegral.integral_comp_sub_left (a:=0) (b:=r) (f:=j) (a+r)).symm

theorem regular_coordinates {k:ℕ} {R r B : ℝ} (h:3≤k) (hR:0<R) (hr:0≤r)
    (f:ℂ→ℝ) (hf:Measurable f) (hb:∀z,|f z|≤B)
    (fr : ∀ z, f (phase (2*(π/k))*z)=f z) (ff : ∀ z, f ((starRingEnd ℂ) z)=f z) :
    let α := π/k
    let a := R*cos α
    let b := R*sin α
    (∫ z in parallel (physical k α R) r,f z) = (∫ z in physical k α R,f z) +
      2*k*((∫ y in Ioo (-b) 0,∫ δ in Ioc 0 r,f (rot α (⟨a+r-δ,y⟩:ℂ))) +
        ∫ θ in Ioo 0 α,∫ δ in Ioc 0 r,(r-δ)*f ((R:ℂ)+(r-δ) • phase θ)) := by
  have hk' : (2:ℝ)<k := by exact_mod_cast (show 2<k by omega)
  have hk0 : (0:ℝ)<k := by linarith
  let α := π/k
  have ha : 0<α := div_pos pi_pos hk0
  have ha' : α<π/2 := by dsimp [α]; exact div_lt_div_of_pos_left pi_pos (by norm_num) hk'
  have hka : (k:ℝ)*α=π := by dsimp [α]; field_simp
  exact (physical_partition h ha ha' hka hR hr f hf hb fr ff).trans (by
    rw [side_coordinates _ _ _ hr f hf hb,corner_coordinates hR ha ha' hr f hf hb])

private theorem equiv_mem {S : Set ℂ} (e:ℂ ≃ₗᵢ[ℝ] ℂ) (he:e '' S=S) (z:ℂ) : e z∈S ↔ z∈S := by
  calc
    e z∈S ↔ e z∈e '' S := by rw [he]
    _ ↔ _ := e.injective.mem_set_image

theorem phys_rot {k:ℕ} {α R:ℝ} (h:0<k) (hk:(k:ℝ)*α=π) :
    rot (2*α) '' physical k α R = physical k α R := by
  rw [←aligned_to_physical]
  calc
    _ = rot α '' (rot (2*α) '' aligned k α R) := by
      rw [image_image,image_image]
      congr 1; funext z; change phase (2*α)*(phase α*z)=phase α*(phase (2*α)*z);ring
    _ = _ := by rw [rotation_inv h hk]

theorem phys_reflect {k:ℕ} {α R:ℝ} (_h:0<k) (hk:(k:ℝ)*α=π) :
    Complex.conjLIE '' physical k α R = physical k α R := by
  apply invariant_hull; intro i
  by_cases hz:i.val=0
  · refine ⟨i,?_⟩
    change R • phase (2*((i.val:ℝ)*α)) = (starRingEnd ℂ) (R • phase (2*((i.val:ℝ)*α)))
    simp [hz,phase,Complex.ext_iff]
  · have hj:k-i.val<k := by omega
    refine ⟨⟨k-i.val,hj⟩,?_⟩
    change R • phase (2*((((k-i.val:ℕ):ℝ))*α))=(starRingEnd ℂ) (R • phase (2*((i:ℝ)*α)))
    rw [Nat.cast_sub i.isLt.le,show 2*((k-(i:ℝ))*α) = -(2*((i:ℝ)*α))+2*π by linarith only [hk],
      phase_period,phase_neg,map_real_smul _ Complex.continuous_conj]

theorem equiv_overlap {S : Set ℂ} (e:ℂ ≃ₗᵢ[ℝ] ℂ) (he:e '' S=S) (hm:MeasurableSet S)
    (r:ℝ) (z:ℂ) :
    volume (closedBall (e z) r ∩ S) = volume (closedBall z r ∩ S) := by
  have heq : e ⁻¹' (closedBall (e z) r ∩ S)=closedBall z r ∩ S := by
    ext x; change (dist (e x) (e z)≤r ∧ e x∈S) ↔ _
    rw [e.isometry.dist_eq,equiv_mem e he];rfl
  rw [← e.measurePreserving.measure_preimage (measurableSet_closedBall.inter hm).nullMeasurableSet,heq]

theorem physical_overlap {k:ℕ} {α R:ℝ} (h:0<k) (hk:(k:ℝ)*α=π) (r:ℝ) (z:ℂ) :
    volume (closedBall (phase (2*α)*z) r ∩ physical k α R) = volume (closedBall z r ∩ physical k α R) ∧
    volume (closedBall ((starRingEnd ℂ) z) r ∩ physical k α R) = volume (closedBall z r ∩ physical k α R) := by
  have hm : MeasurableSet (physical k α R) := ((Set.finite_range _).isCompact_convexHull ℝ).isClosed.measurableSet
  exact ⟨equiv_overlap _ (phys_rot h hk) hm r z,equiv_overlap _ (phys_reflect h hk) hm r z⟩

theorem physical_area_reduce {k:ℕ} {α R:ℝ} (h:3≤k) (ha:0<α) (ha':α<π/2)
    (hk:(k:ℝ)*α=π) (hR:0<R) :
    volume.real (physical k α R) = 2*k*volume.real
      {z : ℂ | z.re≤R*cos α ∧ z.im<0 ∧ 0<R*sin α*z.re+R*cos α*z.im} := by
  classical
  let S := aligned k α R
  have hs : MeasurableSet S := ((Set.finite_range _).isCompact_convexHull ℝ).isClosed.measurableSet
  have hd : S ⊆ closedBall 0 R := in_radius k α hR.le
  let W := wedge (R*cos α) (R*sin α)
  have hpos : 0<k := by omega
  let f : ℂ→ℝ := S.indicator (fun _=>1)
  have hsym := dihedral_disk (B:=1) ha ha' hk hR hR.le f (measurable_const.indicator hs)
    (fun z=>by by_cases hz:z∈S <;> simp [f,hz])
    (fun z=>by
      have hh : phase (2*α)*z∈S ↔ z∈S := equiv_mem _ (rotation_inv hpos hk) z
      by_cases hz:z∈S <;> simp [f,hh,hz])
    (fun z=>by
      have hh : (starRingEnd ℂ) z∈S ↔ z∈S := equiv_mem _ (reflection_inv hpos hk) z
      by_cases hz:z∈S <;> simp [f,hh,hz])
  simp only [f,setIntegral_indicator hs, inter_assoc, inter_eq_right.mpr hd,setIntegral_one_eq_measureReal] at hsym
  have eS : W ∩ S = {z : ℂ | z.re≤R*cos α ∧ z.im<0 ∧ 0<R*sin α*z.re+R*cos α*z.im} := by
    ext z; constructor
    · rintro ⟨hw,hz⟩; exact ⟨side_support hR ha hk z hz,hw.1,hw.2⟩
    · rintro ⟨hx,hy,hxy⟩
      exact ⟨⟨hy,hxy⟩,triangle_in (mul_pos hR (cos_pos_of_mem_Ioo ⟨by linarith,ha'⟩))
        (mul_pos hR (sin_pos_of_pos_of_lt_pi ha (by linarith [pi_pos]))) (convex_convexHull ..)
        (origin hpos ha ha' hk) (endpoints (by omega : 2≤k) α R).1 (endpoints (by omega : 2≤k) α R).2 hx hy.le hxy.le⟩
  have hrot : volume.real (physical k α R) = volume.real S := by
    rw [←aligned_to_physical]
    simpa only [setIntegral_one_eq_measureReal] using (rot α).measurePreserving.setIntegral_image_emb
      (rot α).toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun _ => (1:ℝ)) S
  rw [hrot,←eS];exact hsym

theorem aligned_transport (k:ℕ) (α R r:ℝ) (z:ℂ) :
    volume (closedBall (rot α z) r ∩ physical k α R) = volume (closedBall z r ∩ aligned k α R) ∧
    volume (physical k α R) = volume (aligned k α R) := by
  let e := rot α
  have hS : MeasurableSet (physical k α R) := ((Set.finite_range _).isCompact_convexHull ℝ).isClosed.measurableSet
  have he : e ⁻¹' physical k α R = aligned k α R := by
    rw [←aligned_to_physical]; exact e.injective.preimage_image _
  have heq : e ⁻¹' (closedBall (e z) r ∩ physical k α R) = closedBall z r ∩ aligned k α R := by
    rw [preimage_inter,he]
    congr 1; ext x;change (dist (e x) (e z)≤r ↔ dist x z≤r); rw [e.isometry.dist_eq]
  exact ⟨((rot α).measurePreserving.measure_preimage (measurableSet_closedBall.inter hS).nullMeasurableSet).symm.trans (congrArg volume heq),
    ((rot α).measurePreserving.measure_preimage hS.nullMeasurableSet).symm.trans (congrArg volume he)⟩

theorem parallel_area {k:ℕ} {R r:ℝ} (h:3≤k) (hR:0<R) (hr:0≤r) :
    let α := π/k
    volume.real (parallel (physical k α R) r) = volume.real (physical k α R)+
      (2*k*R*sin α)*r+π*r^2 := by
  let α := π/k
  have hk : (2:ℝ)<k := by exact_mod_cast (show 2<k by omega)
  have ha0 : 0<α := div_pos pi_pos (by linarith)
  have ha1 : α<π/2 := div_lt_div_of_pos_left pi_pos (by norm_num) hk
  have hb : 0≤ R*sin α := (mul_pos hR (sin_pos_of_pos_of_lt_pi ha0 (by linarith [pi_pos]))).le
  have hangle : (k:ℝ)*α=π := by dsimp [α]; field_simp
  have H := regular_coordinates (B:=1) h hR hr (fun _=>1) measurable_const (by simp) (by simp) (by simp)
  dsimp only at H
  have Hlin : (∫ δ in Ioc 0 r,r-δ)=r^2/2 := by
    rw [←intervalIntegral.integral_of_le hr,intervalIntegral.integral_sub
      (f:=fun _ : ℝ => r) (g:=fun t:ℝ => t) (intervalIntegrable_const) (continuous_id.intervalIntegrable ..),
      intervalIntegral.integral_const,integral_id]; simp; ring
  simp only [mul_one,Hlin,integral_const,measureReal_restrict_apply_univ,smul_eq_mul,
    Real.volume_real_Ioc_of_le hr,sub_zero] at H
  change volume.real (parallel (physical k α R) r) = volume.real (physical k α R)+ _+_
  rw [H]
  change volume.real (physical k α R) + 2*(k:ℝ) *
    (volume.real (Ioo (-(R*sin α)) 0)*r+volume.real (Ioo 0 α)*(r^2/2)) = _
  rw [Real.volume_real_Ioo_of_le (neg_nonpos.mpr hb),Real.volume_real_Ioo_of_le ha0.le,
    zero_sub,neg_neg,sub_zero]
  linear_combination r^2*hangle

end CoverageRegularPartition

namespace CoverageRegularEdge
open Set MeasureTheory Real Metric Filter CoverageRegularPartition
open scoped Topology ENNReal
noncomputable section

def point (a y : ℝ) : ℂ := ⟨a,y⟩

private theorem point_add (a y t : ℝ) : point a y + t • (1:ℂ) = point (a+t) y := by
  apply Complex.ext <;> simp [point]

private theorem point_meas : Measurable (fun p : ℝ×ℝ => point p.1 p.2) :=
  Complex.measurableEquivRealProd.symm.measurable

theorem strip_integral {a b r B : ℝ} (hr : 0≤r) (F : ℂ→ℝ) (mf : Measurable F)
    (hB : ∀ z, |F z|≤B) :
    (∫ z in strip a b r, F z) = ∫ y in Ioo (-b) 0, ∫ δ in Ioc 0 r, F (point (a+(r-δ)) y) := by
  have h₀ (z : ℂ) : rot 0 z = z := by
    rw [rot_apply]
    have he : phase 0 = 1 := by simp [phase,Complex.ext_iff]
    rw [he,one_mul]
  simpa only [h₀,point,add_sub_assoc] using side_coordinates a b 0 hr F mf hB

private theorem edge_rectangle {a b y : ℝ} (ha : 0<a) (hb : 0<b) (hy : y∈Ioo (-b) 0) :
    ∃ d h : ℝ, 0<d ∧ 0<h ∧ ∀ z ∈ CoverageEdge.rectangle d h,
      (point a y+z).re≤a ∧ (point a y+z).im≤0 ∧
      0≤ b*(point a y+z).re+a*(point a y+z).im := by
  let h := min (b+y) (-y)/2
  have hh : 0<h := half_pos (lt_min (by linarith [hy.1]) (neg_pos.mpr hy.2))
  let d := a*h/b
  have hd : 0<d := div_pos (mul_pos ha hh) hb
  have hd' : b*d=a*h := by dsimp [d]; field_simp
  have hi : 2*h≤b+y := by dsimp [h]; linarith [min_le_left (b+y) (-y)]
  have hj : h≤ -y := by dsimp [h] at *; linarith [min_le_right (b+y) (-y)]
  refine ⟨d,h,hd,hh,?_⟩
  intro z hz
  obtain ⟨hx₁,hx₂,hy₁⟩ := hz
  obtain ⟨hy₂,hy₃⟩ := abs_le.mp hy₁
  change a+z.re≤a ∧ y+z.im≤0 ∧ 0≤b*(a+z.re)+a*(y+z.im)
  refine ⟨by linarith,by linarith,?_⟩
  nlinarith only [mul_le_mul_of_nonneg_left hx₁ hb.le, mul_le_mul_of_nonneg_left hy₂ ha.le,
    mul_le_mul_of_nonneg_left hi ha.le,hd']

theorem edge_cap {S : Set ℂ} {a b r y : ℝ} (ha : 0<a) (hb : 0<b) (hr : 0<r)
    (hy : y∈Ioo (-b) 0) (hS : Convex ℝ S) (hO : 0∈S)
    (hV : point a (-b)∈S) (hM : point a 0∈S) (hsup : ∀ z∈S, z.re≤a)
    (hs : volume S ≠ 0) (ht : volume S ≠ ⊤) :
    CoverageAsymptotic.CapAt 2 none (fun δ => (CoverageLaw.overlap S r (point (a+(r-δ)) y)).toReal) := by
  obtain ⟨d,h,hd,hh,hin⟩ := edge_rectangle ha hb hy
  have hout (z : ℂ) (hz : point a y + (1:ℂ)*z∈S) : z.re≤0 := by
    rw [one_mul] at hz
    have H := hsup _ hz
    change a+z.re≤a at H
    linarith
  have hi (z : ℂ) (hz : z∈CoverageEdge.rectangle d h) : point a y+(1:ℂ)*z∈S := by
    rw [one_mul]
    obtain ⟨h₁,h₂,h₃⟩ := hin z hz
    exact triangle_in ha hb hS hO hV hM h₁ h₂ h₃
  have H := CoverageEdge.oriented_div_sq (by simp : ‖(1:ℂ)‖=1) hr hd hh hout hi
  have H' := H.atTop_mul_const (inv_pos.mpr (ENNReal.toReal_pos hs ht))
  apply H'.congr
  intro δ
  rw [point_add]
  simp only [CoverageLaw.overlap,ENNReal.toReal_div,Real.rpow_two,measureReal_def,←div_eq_mul_inv]
  exact div_right_comm ..

theorem strip_limit {S : Set ℂ} {a b r D : ℝ} (ha : 0<a) (hb : 0<b) (hr : 0<r)
    (hS : Convex ℝ S) (hO : 0∈S) (hV : point a (-b)∈S) (hM : point a 0∈S)
    (hsup : ∀ z∈S, z.re≤a) (hdia : ∀ x∈S, ∀ y∈S, dist x y≤D)
    (hs : volume S ≠ 0) (ht : volume S ≠ ⊤) :
    Tendsto (fun n : ℕ => (n:ℝ)^(1/2:ℝ) * ∫ z in strip a b r, (1-(CoverageLaw.overlap S r z).toReal)^n)
      atTop (𝓝 0) := by
  let f (y δ : ℝ) := (CoverageLaw.overlap S r (point (a+(r-δ)) y)).toReal
  let μ := (volume : Measure ℝ).restrict (Ioo (-b) 0)
  let c := 1/(max D r)^2
  have hm := (CoveragePlane.measurable_overlap S r hs ht).ennreal_toReal
  have mf : Measurable (Function.uncurry f) := hm.comp (point_meas.comp
    ((measurable_const.add (measurable_const.sub measurable_snd)).prodMk measurable_fst))
  have hc : 0<c := by dsimp [c]; have := hr.trans_le (le_max_right D r); positivity
  have low (y : ℝ) (hy : y∈Ioo (-b) 0) (δ : ℝ) (hd : δ∈Ioc 0 r) : c*δ^(2:ℝ) ≤ f y δ := by
    have hz : point a y ∈ S := triangle_in ha hb hS hO hV hM le_rfl hy.2.le
      (by change 0≤b*a+a*y; nlinarith only [mul_pos ha (show 0<b+y by linarith [hy.1])])
    rw [Real.rpow_two]
    apply CoverageConvex.uniform_lower hS hs ht hz hr (hdia _ hz) ⟨hd.1.le,hd.2⟩
    rw [←point_add,dist_eq_norm,add_sub_cancel_left,norm_smul,norm_one,mul_one,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hd.2)]
  have _ : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have he : ∀ᵐ y : ℝ ∂μ, y∈Ioo (-b) 0 := ae_restrict_mem measurableSet_Ioo
  have H := CoverageAsymptotic.boundary μ f (fun _ _ => 1) (fun _ => none) (fun _ => 1)
    (by norm_num : (0:ℝ)<2) hr hc zero_le_one mf measurable_const
    (Eventually.of_forall fun _ _ _ => CoverageConvex.fraction_le_one hs ht r _)
    (he.mono fun y hy => low y hy) (Eventually.of_forall fun _ _ _ => (by norm_num : |(1:ℝ)|≤1))
    (he.mono fun _ hy => edge_cap ha hb hr hy hS hO hV hM hsup hs ht)
    (Eventually.of_forall fun _ => tendsto_const_nhds)
  simp only [μ,one_mul,CoverageAsymptotic.coefficient,integral_zero] at H
  apply H.congr
  intro n
  congr 1
  symm
  apply strip_integral hr.le _ ((measurable_const.sub hm).pow_const n) (B:=1)
  intro z
  change |(1-(CoverageLaw.overlap S r z).toReal)^n|≤1
  rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr (CoverageConvex.fraction_le_one hs ht r z)) n)]
  exact pow_le_one₀ (sub_nonneg.mpr (CoverageConvex.fraction_le_one hs ht r z)) (by
    linarith [ENNReal.toReal_nonneg (a:=CoverageLaw.overlap S r z)])

theorem aligned_volume_bounds {k : ℕ} {β R : ℝ} (hk : 3≤k) (hβ : 0<β) (hβ' : β<π/2)
    (hkβ : (k:ℝ)*β=π) (hR : 0<R) :
    volume (aligned k β R) ≠ 0 ∧ volume (aligned k β R) ≠ ⊤ := by
  let S := aligned k β R
  let a := R*cos β
  let b := R*sin β
  have ha : 0<a := mul_pos hR (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hβ'⟩)
  have hb : 0<b := mul_pos hR (sin_pos_of_pos_of_lt_pi hβ (by linarith [pi_pos]))
  have hO := origin (by omega : 0<k) hβ hβ' hkβ (R:=R)
  obtain ⟨hV,hM⟩ := endpoints (by omega : 2≤k) β R
  have hC : Convex ℝ S := convex_convexHull ..
  have hsub : {z : ℂ | z.re≤a ∧ z.im<0 ∧ 0<b*z.re+a*z.im} ⊆ S :=
    fun _ hz => triangle_in ha hb hC hO hV hM hz.1 hz.2.1.le hz.2.2.le
  have hs : volume S ≠ 0 := by
    intro h
    have he := CoverageRegularPolygon.half_triangle_area ha hb
    rw [measureReal_def,measure_mono_null hsub h,ENNReal.toReal_zero] at he
    linarith [mul_pos ha hb]
  have ht : IsCompact S := (Set.finite_range _).isCompact_convexHull ℝ
  exact ⟨hs,ht.measure_lt_top.ne⟩

theorem aligned_strip {k : ℕ} {β R r : ℝ} (hk : 3≤k) (hβ : 0<β) (hβ' : β<π/2)
    (hkβ : (k:ℝ)*β=π) (hR : 0<R) (hr : 0<r) :
    Tendsto (fun n : ℕ => (n:ℝ)^(1/2:ℝ) * ∫ z in strip (R*cos β) (R*sin β) r,
      (1-(CoverageLaw.overlap (aligned k β R) r z).toReal)^n) atTop (𝓝 0) := by
  let S := aligned k β R
  let a := R*cos β
  let b := R*sin β
  have ha : 0<a := mul_pos hR (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hβ'⟩)
  have hb : 0<b := mul_pos hR (sin_pos_of_pos_of_lt_pi hβ (by linarith [pi_pos]))
  have hO := origin (by omega : 0<k) hβ hβ' hkβ (R:=R)
  obtain ⟨hV,hM⟩ := endpoints (by omega : 2≤k) β R
  have hC : Convex ℝ S := convex_convexHull ..
  obtain ⟨hs,ht⟩ := aligned_volume_bounds hk hβ hβ' hkβ hR
  have hdia (x : ℂ) (hx : x∈S) (y : ℂ) (hy : y∈S) : dist x y≤2*R := by
    have h₁ := in_radius k β hR.le hx
    have h₂ := in_radius k β hR.le hy
    rw [mem_closedBall] at h₁ h₂
    linarith [dist_triangle x 0 y,dist_comm (0:ℂ) y]
  exact strip_limit ha hb hr hC hO hV hM (side_support hR hβ hkβ) hdia hs ht

theorem rotated_overlap (k : ℕ) (β R r : ℝ) (z : ℂ) :
    CoverageLaw.overlap (physical k β R) r (rot β z) = CoverageLaw.overlap (aligned k β R) r z := by
  obtain ⟨ha,hb⟩ := aligned_transport k β R r z
  simp only [CoverageLaw.overlap,ha,hb]

theorem physical_side {k : ℕ} {β R r : ℝ} (hk : 3≤k) (hβ : 0<β) (hβ' : β<π/2)
    (hkβ : (k:ℝ)*β=π) (hR : 0<R) (hr : 0<r) :
    Tendsto (fun n : ℕ => (n:ℝ)^(1/2:ℝ) * ∫ y in Ioo (-(R*sin β)) 0, ∫ δ in Ioc 0 r,
      (1-(CoverageLaw.overlap (physical k β R) r (rot β (⟨R*cos β+r-δ,y⟩:ℂ))).toReal)^n) atTop (𝓝 0) := by
  let S := aligned k β R
  obtain ⟨hs,ht⟩ := aligned_volume_bounds hk hβ hβ' hkβ hR
  have mf : Measurable (fun z => (CoverageLaw.overlap S r z).toReal) :=
    (CoveragePlane.measurable_overlap S r hs ht).ennreal_toReal
  have le_one (z : ℂ) : (CoverageLaw.overlap S r z).toReal≤1 := CoverageConvex.fraction_le_one hs ht r z
  apply (aligned_strip hk hβ hβ' hkβ hR hr).congr
  intro n
  congr 1
  simp_rw [rotated_overlap,add_sub_assoc]
  apply strip_integral hr.le _ ((measurable_const.sub mf).pow_const n) (B:=1)
  intro z
  change |(1-(CoverageLaw.overlap S r z).toReal)^n|≤1
  rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr (le_one z)) n)]
  exact pow_le_one₀ (sub_nonneg.mpr (le_one z)) (by linarith [ENNReal.toReal_nonneg (a:=CoverageLaw.overlap S r z)])

end
end CoverageRegularEdge

namespace CoverageRegularAnswer
open Set Metric MeasureTheory Real Filter CoverageRegularPartition CoverageRegularPolygon
open scoped ENNReal Topology Pointwise





private theorem angle_facts {k : ℕ} (hk : 3≤k) :
    0<angle k ∧ angle k<π/2 ∧ (k:ℝ)*angle k=π := by
  have hn : (2:ℝ)<k := by exact_mod_cast (show 2<k by omega)
  have hn' : (0:ℝ)<k := by linarith
  unfold angle
  exact ⟨div_pos pi_pos hn',div_lt_div_of_pos_left pi_pos (by norm_num) hn,by field_simp⟩

theorem area_eq {k : ℕ} {R : ℝ} (hk : 3≤k) (hR : 0<R) :
    volume.real (polygon k R) = polyArea k R := by
  obtain ⟨ha,ha',hka⟩ := angle_facts hk
  change volume.real (physical k (angle k) R) = _
  rw [physical_area_reduce hk ha ha' hka hR,half_triangle_area
    (mul_pos hR (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],ha'⟩))
    (mul_pos hR (sin_pos_of_pos_of_lt_pi ha (by linarith [pi_pos])))]
  unfold polyArea
  rw [sin_two_mul]; ring

theorem regular_limit {k : ℕ} {R r : ℝ} (hk : 3≤k) (hR : 0<R) (hr : 0<r) :
    Tendsto (fun n : ℕ => (n:ℝ)^(1/2:ℝ) *
      (polyArea k R + (2*k*R*sin (angle k))*r + π*r^2 -
       (CoverageLaw.expected (CoverageLaw.centerLaw (polygon k R)) n r).toReal))
      atTop (𝓝 (constant k R r)) := by
  let α := angle k
  let S := polygon k R
  obtain ⟨ha,ha',hka⟩ := angle_facts hk
  obtain ⟨hs,ht⟩ := volume_bounds hk hR
  have hcomp : IsCompact S := CoverageRegularPolygon.compact ..
  have hpar := compact_parallel hcomp r
  let miss := fun (n:ℕ) (z:ℂ) => (1-(CoverageLaw.overlap S r z).toReal)^n
  have hm (n : ℕ) : Measurable (miss n) := (measurable_const.sub
    (CoveragePlane.measurable_overlap S r hs ht).ennreal_toReal).pow_const n
  have hb (n : ℕ) (z : ℂ) : |miss n z|≤1 := by
    have hle := CoverageConvex.fraction_le_one hs ht r z
    have h0 : 0 ≤ (CoverageLaw.overlap S r z).toReal := ENNReal.toReal_nonneg
    change |(1-(CoverageLaw.overlap S r z).toReal)^n|≤1
    rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hle) n)]
    exact pow_le_one₀ (sub_nonneg.mpr hle) (by linarith)
  have hout (z : ℂ) (hz : z ∉ parallel S r) : CoverageLaw.overlap S r z=0 := by
    have eq : closedBall z r ∩ S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy =>
      hz ⟨y,hy.2,(dist_comm z y) ▸ hy.1⟩
    simp [CoverageLaw.overlap,eq]
  have hin := CoverageConvex.interior_negligible (S:=S) (convex_convexHull ..) hs ht
    hcomp.isClosed.measurableSet hr (fun _ hx _ hy => CoverageRegularPolygon.diameter k hR.le hx hy) (1/2:ℝ)
  have hside := CoverageRegularEdge.physical_side hk ha ha' hka hR hr
  have hcorner := corner_layer_window hk hR hr (lo:=0) (hi:=α) (neg_nonpos.mpr ha.le) le_rfl
  have lim := hin.add ((hside.add hcorner).const_mul (2*(k:ℝ)))
  rw [zero_add,zero_add,window_constant hk hR r (neg_nonpos.mpr ha.le) le_rfl,area_eq hk hR] at lim
  apply lim.congr
  intro n
  have deficit := CoveragePlane.expected_defect hs ht hpar.isClosed.measurableSet hpar.measure_lt_top.ne hout n
  have areaP := parallel_area hk hR hr.le
  change volume.real (parallel S r)=volume.real S+(2*k*R*sin α)*r+π*r^2 at areaP
  rw [areaP,area_eq hk hR] at deficit
  let lift (v : ℝ≥0∞) := (1-(v/volume S).toReal)^n
  have symm (z : ℂ) := physical_overlap (R:=R) (show 0<k by omega) hka r z
  have hrot (z : ℂ) : miss n (phase (2*α)*z)=miss n z := congrArg lift (symm z).1
  have href (z : ℂ) : miss n ((starRingEnd ℂ) z)=miss n z := congrArg lift (symm z).2
  have coord := regular_coordinates hk hR hr.le (miss n) (hm n) (hb n) hrot href
  change _ = (n:ℝ)^(1/2:ℝ)*(polyArea k R + (2*k*R*sin α)*r + π*r^2 -
    (CoverageLaw.expected (CoverageLaw.centerLaw S) n r).toReal)
  rw [deficit]
  change _ = (n:ℝ)^(1/2:ℝ)*(∫ z in parallel S r,miss n z)
  change (∫ z in parallel S r,miss n z) = _ at coord
  rw [coord]
  exact (show ∀ a b c s m : ℝ, s*a+m*(s*b+s*c)=s*(a+m*(b+c)) by intros; ring) _ _ _ _ _

end CoverageRegularAnswer

end OMA.S_mo_106250

open OMA.S_mo_106250

theorem OMA.solution : type_of% @OMA.S_mo_106250.main := by
  exact ⟨fun _ hs ht n r => CoverageLaw.uniform_integral hs ht n r,
    fun _ _ hR hr => CoverageAnswer.circle hR hr,
    fun _ _ hs hr => CoverageSquareAnswer.square_limit hs hr,
    fun _ _ _ hk hR hr => CoverageRegularAnswer.regular_limit hk hR hr⟩
