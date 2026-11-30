import OMAStatements.S_mo_366424

namespace OMA.S_mo_366424

namespace HullCubes
open Set Filter MeasureTheory Finset
open scoped ENNReal Topology
noncomputable section






private theorem positions_cont (m d : ℕ) (t : Fin (m+1)) :
    Continuous (fun x : Input m d => positions x t) := by
  apply continuous_pi
  intro j
  unfold positions
  apply continuous_finsetSum
  intro q _
  by_cases h : q.val<t.val <;> simp [h,continuous_apply,continuous_const]

theorem exposed {m d : ℕ} (x : Input m d) :
    Good x ↔ ∀ t, ∃ f : StrongDual ℝ (Fin d → ℝ), ∀ s, s≠t → f (positions x s)<f (positions x t) := by
  constructor
  · intro h t
    let S : Set (Fin d → ℝ) := positions x '' ({t}ᶜ : Set (Fin (m+1)))
    have hn : positions x t ∉ convexHull ℝ S := by
      exact fun hh => (h _ _ hh) (Set.mem_singleton t)
    obtain ⟨f,u,hf,hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ S)
      (((Set.toFinite _).image (positions x)).isCompact_convexHull (𝕜:=ℝ)).isClosed hn
    exact ⟨f,fun s hs => (hf _ (subset_convexHull _ _ ⟨s,hs,rfl⟩)).trans hu⟩
  · intro h s t ht
    by_contra hts
    obtain ⟨f,hf⟩ := h t
    have hsub : positions x '' s ⊆ {y | f y < f (positions x t)} := by
      rintro _ ⟨v,hv,rfl⟩
      exact hf v (fun e => hts (e ▸ hv))
    have hc : Convex ℝ {y | f y < f (positions x t)} :=
      (convex_Iio _).linear_preimage f.toLinearMap
    exact lt_irrefl (f (positions x t)) (convexHull_min hsub hc ht)

theorem good_open (m d : ℕ) : IsOpen {x : Input m d | Good x} := by
  have e : {x : Input m d | Good x} =
      ⋂ t : Fin (m+1), ⋃ f : StrongDual ℝ (Fin d → ℝ),
        ⋂ s : {s : Fin (m+1) // s ≠ t}, {x | f (positions x s.val)<f (positions x t)} := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,Set.mem_iUnion,exposed,Subtype.forall]
  rw [e]
  exact isOpen_iInter_of_finite fun t => isOpen_iUnion fun f => isOpen_iInter_of_finite fun s =>
    isOpen_lt (f.continuous.comp (positions_cont m d s.val)) (f.continuous.comp (positions_cont m d t))

variable {ι : Type*} [Fintype ι]

def cube (ι : Type*) := Set.univ.pi (fun _ : ι => Set.Ico (0:ℝ) 1)





def region (E : Set (ι → ℝ)) (j : ℕ) : Set (ι → ℝ) :=
  ⋃ a ∈ inner E j, cell a

theorem cell_volume {K : ℕ} (a : ι → Fin K) (_hK : 0<K) :
    volume (cell a) = (ENNReal.ofReal (1/(K:ℝ)))^(Fintype.card ι) := by
  rw [cell,volume_pi_pi]
  simp only [Real.volume_Ico]
  have he (i : ι) : (((a i).val:ℝ)+1)/K - (a i).val/K = 1/(K:ℝ) := by ring
  simp [he]

omit [Fintype ι] in
theorem cell_disjoint {K : ℕ} (hK : 0<K) {a b : ι → Fin K} (hab : a≠b) :
    Disjoint (cell a) (cell b) := by
  refine Set.disjoint_left.mpr ?_
  intro x hxa hxb
  apply hab
  funext i
  apply Fin.ext
  have ha := hxa i (mem_univ i)
  have hb := hxb i (mem_univ i)
  have hp : 0<(K:ℝ) := by exact_mod_cast hK
  have aa := (div_le_iff₀ hp).mp ha.1
  have ab := (lt_div_iff₀ hp).mp ha.2
  have ba := (div_le_iff₀ hp).mp hb.1
  have bb := (lt_div_iff₀ hp).mp hb.2
  exact_mod_cast (show ((a i).val:ℤ) = (b i).val by
    have h₁ : (a i).val < (b i).val+1 := by exact_mod_cast aa.trans_lt bb
    have h₂ : (b i).val < (a i).val+1 := by exact_mod_cast ba.trans_lt ab
    omega)

theorem region_volume (E : Set (ι → ℝ)) (j : ℕ) :
    volume (region E j) = (inner E j).card *
      (ENNReal.ofReal (1/(2^j:ℝ)))^(Fintype.card ι) := by
  classical
  rw [region, measure_biUnion_finset]
  · simp [cell_volume _ (show 0<2^j by positivity)]
  · intro a _ b _ h; exact cell_disjoint (by positivity) h
  · intro a _; exact MeasurableSet.univ_pi fun _ => measurableSet_Ico

private theorem inner_cell (E : Set (ι → ℝ)) (j : ℕ) {x : ι → ℝ} :
    x ∈ region E j ↔ ∃ a : ι → Fin (2^j), x ∈ cell a ∧ cell a ⊆ E := by
  classical
  simp [region,inner,and_comm]

omit [Fintype ι] in
theorem locate (K : ℕ) (hK : 0<K) {x : ι → ℝ} (hx : x∈cube ι) :
    ∃ a : ι → Fin K, x∈cell a := by
  have hk : 0<(K:ℝ) := by exact_mod_cast hK
  have hu (i : ι) := hx i (mem_univ i)
  have hn (i : ι) : 0≤x i*K := mul_nonneg (hu i).1 hk.le
  have hb (i : ι) : ⌊x i*K⌋₊<K := (Nat.floor_lt (hn i)).mpr (by simpa using mul_lt_mul_of_pos_right (hu i).2 hk)
  refine ⟨fun i => ⟨_,hb i⟩,?_⟩
  intro i _
  exact ⟨(div_le_iff₀ hk).mpr (Nat.floor_le (hn i)),(lt_div_iff₀ hk).mpr (Nat.lt_floor_add_one _)⟩

omit [Fintype ι] in
theorem cell_cube {K : ℕ} (hK : 0<K) (a : ι → Fin K) : cell a ⊆ cube ι := by
  intro x hx i _
  have hi := hx i (mem_univ i)
  have hk : 0<(K:ℝ) := by exact_mod_cast hK
  refine ⟨(by positivity : 0≤((a i).val:ℝ)/K).trans hi.1,hi.2.trans_le ?_⟩
  rw [div_le_iff₀ hk,one_mul]
  exact_mod_cast (a i).isLt

private theorem cell_dist {K : ℕ} (hk : 0<K) (a : ι → Fin K) {x y : ι → ℝ}
    (hx : x∈cell a) (hy : y∈cell a) : dist x y ≤ 1/(K:ℝ) := by
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  have hh := hx i (mem_univ i)
  have hg := hy i (mem_univ i)
  have E : (((a i).val:ℝ)+1)/K = (a i).val/K + 1/K := by ring
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith [hh.1,hh.2,hg.1,hg.2]

private def parent {j : ℕ} (a : ι → Fin (2^(j+1))) : ι → Fin (2^j) := fun i =>
  ⟨(a i).val/2, by have h : (a i).val < 2^j*2 := (a i).isLt; omega⟩

omit [Fintype ι] in
private theorem cell_parent {j : ℕ} (a : ι → Fin (2^(j+1))) : cell a ⊆ cell (parent a) := by
  intro x hx i _
  have h := hx i (mem_univ i)
  change ((a i).val:ℝ)/(2^(j+1):ℕ) ≤ x i ∧ x i < (((a i).val:ℝ)+1)/(2^(j+1):ℕ) at h
  simp only [pow_succ,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h
  have hlo : (2:ℝ)*(((a i).val/2:ℕ):ℝ) ≤ (a i).val := by exact_mod_cast (show 2*((a i).val/2) ≤ (a i).val by omega)
  have hhi : ((a i).val:ℝ)+1 ≤ 2*((((a i).val/2:ℕ):ℝ)+1) := by exact_mod_cast (show (a i).val+1 ≤ 2*((a i).val/2+1) by omega)
  change (((a i).val/2:ℕ):ℝ)/(2^j:ℕ) ≤ x i ∧ x i < ((((a i).val/2:ℕ):ℝ)+1)/(2^j:ℕ)
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  have hk : 0<(2:ℝ)^j := by positivity
  constructor
  · apply (div_le_iff₀ hk).mpr
    have hr := (div_le_iff₀ (mul_pos hk (by norm_num : (0:ℝ)<2))).mp h.1
    linarith [mul_assoc (x i) ((2:ℝ)^j) 2]
  · apply (lt_div_iff₀ hk).mpr
    have hr := (lt_div_iff₀ (mul_pos hk (by norm_num : (0:ℝ)<2))).mp h.2
    linarith [mul_assoc (x i) ((2:ℝ)^j) 2]

theorem region_mono (E : Set (ι → ℝ)) : Monotone (region E) := by
  apply monotone_nat_of_le_succ
  intro j x hx
  obtain ⟨a,hx,hE⟩ := (inner_cell E _).mp hx
  obtain ⟨b,hb⟩ := locate (2^(j+1)) (by positivity) (cell_cube (by positivity) a hx)
  have e : parent b=a := by
    by_contra hh
    exact Set.disjoint_left.mp (cell_disjoint (by positivity) hh) (cell_parent b hb) hx
  exact (inner_cell E _).mpr ⟨b,hb,(cell_parent b).trans (e ▸ hE)⟩

theorem union_region (E : Set (ι → ℝ)) (hE : IsOpen E) :
    ⋃ j, region E j = cube ι ∩ E := by
  ext x
  constructor
  · intro h
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
    obtain ⟨a,ha,he⟩ := (inner_cell E j).mp hj
    exact ⟨cell_cube (by positivity) a ha,he ha⟩
  · rintro ⟨hx,he⟩
    obtain ⟨ε,hε,ball⟩ := Metric.isOpen_iff.mp hE x he
    obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1/(2:ℝ))<1)
    obtain ⟨a,ha⟩ := locate (2^j) (by positivity) hx
    refine Set.mem_iUnion.mpr ⟨j,(inner_cell E j).mpr ⟨a,ha,?_⟩⟩
    intro y hy
    apply ball
    apply lt_of_le_of_lt (cell_dist (by positivity) a hy ha)
    simpa [div_pow] using hj

theorem open_volume (E : Set (ι → ℝ)) (hE : IsOpen E) :
    volume (cube ι ∩ E) =
      ⨆ j : ℕ, (inner E j).card * (ENNReal.ofReal (1/(2^j:ℝ)))^(Fintype.card ι) := by
  rw [←union_region E hE,(region_mono E).measure_iUnion]
  simp_rw [region_volume]

def probability (n d : ℕ) := volume (cube (Fin n × Fin d) ∩ {x : Input n d | Good x})

theorem probability_count (m d : ℕ) :
    probability m d = ⨆ j : ℕ, (inner {x : Input m d | Good x} j).card *
      (ENNReal.ofReal (1/(2^j:ℝ)))^(m*d) := by
  simpa [probability] using open_volume _ (good_open m d)

end
end HullCubes

namespace HullOriginal
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Pointwise

noncomputable section
open HullCubes



instance : IsProbabilityMeasure unitLaw := ⟨by simp [unitLaw, Real.volume_Ico]⟩



theorem iid_cube (ι : Type*) [Fintype ι] :
    iid ι = volume.restrict (cube ι) := by
  exact (Measure.restrict_pi_pi (fun _ : ι => (volume : Measure ℝ)) (fun _ => Ico 0 1)).symm

def omitFirst {m d : ℕ} (x : Input (m+1) d) : Input m d := fun q => x (q.1.succ,q.2)

theorem omitFirst_preserving (m d : ℕ) : MeasurePreserving (@omitFirst m d)
    (iid (Fin (m+1) × Fin d)) (iid (Fin m × Fin d)) := by
  let g : Fin m × Fin d → Fin (m+1) × Fin d := fun q => (q.1.succ,q.2)
  have inj : Function.Injective g := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    simpa [g] using h
  have hi : iIndepFun (fun i (x : Input (m+1) d) => x i) (iid _) :=
    iIndepFun_pi (X:=fun _ => id) (fun _ => aemeasurable_id)
  have hsub := iIndepFun.precomp inj hi
  refine ⟨measurable_pi_lambda _ (fun i => measurable_pi_apply (g i)), ?_⟩
  calc
    _ = Measure.pi (fun i => (iid _).map (Function.eval (g i))) :=
      hsub.map_fun_eq_pi_map (fun i => (measurable_pi_apply (g i)).aemeasurable)
    _ = _ := by
      unfold iid
      simp_rw [(measurePreserving_eval (fun _ => unitLaw) _).map_eq]



theorem arrive_eq {m d : ℕ} (x : Input (m+1) d) :
    arrive x = fun t => (fun j => x (0,j)) + positions (omitFirst x) t := by
  funext t j
  simp [arrive,positions,omitFirst,Fin.sum_univ_succ]
  apply Finset.sum_congr rfl
  intro i _
  have e : i.succ ≤ t ↔ i.val < t.val := by change i.val+1 ≤ t.val ↔ _; omega
  simp only [e]

theorem translate {ι V : Type*} [AddCommGroup V] [Module ℝ V] (p : ι → V) (v : V) :
    ConvexIndependent ℝ (fun i => v + p i) ↔ ConvexIndependent ℝ p := by
  have image_eq (s : Set ι) : (fun i => v + p i) '' s = v +ᵥ (p '' s) := by
    exact (Set.image_image _ _ _).symm
  have mem (s : Set ι) (i : ι) : v+p i ∈ convexHull ℝ ((fun k => v+p k) '' s) ↔
      p i ∈ convexHull ℝ (p '' s) := by
    rw [image_eq,convexHull_vadd]
    exact vadd_mem_vadd_set_iff
  exact forall_congr' fun s => forall_congr' fun i => imp_congr_left (mem s i)



theorem probability_eq (m d : ℕ) : probability m d = HullCubes.probability m d := by
  have eq : {x : Input (m+1) d | ConvexIndependent ℝ (arrive x)} =
      omitFirst ⁻¹' {x : Input m d | Good x} := by
    ext x
    change ConvexIndependent ℝ (arrive x) ↔ ConvexIndependent ℝ (positions (omitFirst x))
    rw [arrive_eq,translate]
  rw [probability,eq,(omitFirst_preserving m d).measure_preimage (good_open m d).measurableSet.nullMeasurableSet,
    iid_cube,Measure.restrict_apply (good_open m d).measurableSet,Set.inter_comm]
  rfl

end
end HullOriginal

noncomputable section
namespace HullOrientation
open Finset Set Matrix

abbrev Point (d : ℕ) := Fin d → ℝ

def liftPoint {d : ℕ} (x : Point d) : Fin (d+1) → ℝ := Fin.cons 1 x

def augmented {d : ℕ} (a : Fin (d+1) → Point d) : Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
  fun i j => liftPoint (a j) i

def orient {d : ℕ} {I : Type*} (p : I → Point d) (t : Fin (d+1) → I) : ℝ :=
  (augmented (p ∘ t)).det

theorem mulVec_eq {d : ℕ} (a : Fin (d+1) → Point d) (x : Point d) (w : Fin (d+1) → ℝ) :
    (augmented a).mulVec w = liftPoint x ↔ (∑ i, w i) = 1 ∧ (∑ i, w i • a i) = x := by
  constructor
  · intro h
    constructor
    · simpa [augmented, liftPoint, Matrix.mulVec, dotProduct] using congrFun h 0
    · funext i
      simpa [augmented, liftPoint, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
        using congrFun h i.succ
  · rintro ⟨h,h'⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [augmented, liftPoint, Matrix.mulVec, dotProduct]
    · simpa [augmented, liftPoint, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
        using congrFun h' j

private theorem mem_iff_weights {d : ℕ} (a : Fin (d+1) → Point d) (x : Point d) :
    x ∈ convexHull ℝ (Set.range a) ↔ ∃ w, (∀ i, 0 ≤ w i) ∧ (augmented a).mulVec w = liftPoint x := by
  classical
  constructor
  · rw [convexHull_range_eq_exists_affineCombination]
    rintro ⟨s,w,hw,h₁,hx⟩
    rw [s.affineCombination_eq_linear_combination a w h₁] at hx
    refine ⟨fun i => if i ∈ s then w i else 0, fun i => ?_, (mulVec_eq _ _ _).mpr ⟨?_,?_⟩⟩
    · dsimp only
      split_ifs with h
      · exact hw i h
      · rfl
    · simpa using h₁
    · simpa [ite_smul] using hx
  · rintro ⟨w,h₀,h⟩
    obtain ⟨h₁,hx⟩ := (mulVec_eq _ _ _).mp h
    exact mem_convexHull_of_exists_fintype w a h₀ h₁ (fun i => Set.mem_range_self i) hx

private def bary {d : ℕ} (a : Fin (d+1) → Point d) (x : Point d) :=
  (augmented a).det⁻¹ • (augmented a).cramer (liftPoint x)

private theorem bary_solution {d : ℕ} (a : Fin (d+1) → Point d) (x : Point d)
    (h : (augmented a).det ≠ 0) : (augmented a).mulVec (bary a x) = liftPoint x := by
  rw [bary, Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ h, one_smul]

theorem mem_simplex_iff {d : ℕ} (a : Fin (d+1) → Point d) (x : Point d)
    (h : (augmented a).det ≠ 0) :
    x ∈ convexHull ℝ (Set.range a) ↔ ∀ i, 0 ≤ (augmented (Function.update a i x)).det * (augmented a).det := by
  classical
  have hik := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  have hs : x ∈ convexHull ℝ (Set.range a) ↔ ∀ i, 0 ≤ bary a x i := by
    rw [mem_iff_weights]
    constructor
    · rintro ⟨w,hw,hx⟩
      rwa [← hik (hx.trans (bary_solution a x h).symm)]
    · intro hw
      exact ⟨_,hw,bary_solution a x h⟩
  rw [hs]
  apply forall_congr'
  intro i
  have he : (augmented a).updateCol i (liftPoint x) = augmented (Function.update a i x) := by
    ext k j
    by_cases hji : j=i <;> simp [augmented, Function.update, hji]
  simp only [bary, Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, he]
  by_cases hd : 0 < (augmented a).det
  · rw [mul_nonneg_iff_of_pos_left (inv_pos.mpr hd), mul_nonneg_iff_of_pos_right hd]
  · have hn : (augmented a).det < 0 := lt_of_le_of_ne (le_of_not_gt hd) h
    have hn' := inv_lt_zero.mpr hn
    simp [mul_nonneg_iff, hn.not_ge, (inv_lt_zero.mpr hn).not_ge, hn.le, hn'.le]

private theorem small_witness {d : ℕ} {I : Type*} [LinearOrder I] [Fintype I]
    (p : I → Point d) (s : Finset I) (x : Point d) (hs : d+1 ≤ s.card)
    (hx : x ∈ convexHull ℝ (p '' (s : Set I))) :
    ∃ (t : Fin (d+1) ↪o I), (∀ j, t j ∈ s) ∧ x ∈ convexHull ℝ (Set.range (p ∘ t)) := by
  classical
  rw [convexHull_eq_union] at hx
  simp only [Set.mem_iUnion, exists_prop] at hx
  obtain ⟨a,ha,hi,hx⟩ := hx
  choose lift hl hl' using fun j : a => ha j.property
  let c := Finset.univ.image lift
  have hc : c ⊆ s := by
    intro v hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact hl j
  have hcard : a.card ≤ d+1 := by
    have h₁ := hi.card_le_finrank_succ
    have h₂ := (vectorSpan ℝ (Set.range ((↑) : a → Point d))).finrank_le
    simpa using h₁.trans (Nat.add_le_add_right h₂ 1)
  have hc' : c.card ≤ d+1 := (Finset.card_image_le (s := (Finset.univ : Finset a)) (f := lift)).trans (by simpa using hcard)
  obtain ⟨b,hcb,hbs,hb⟩ := exists_subsuperset_card_eq hc hc' hs
  refine ⟨b.orderEmbOfFin hb,fun j => hbs (b.orderEmbOfFin_mem hb j), ?_⟩
  apply convexHull_mono (𝕜 := ℝ) (s := (a : Set (Point d))) ?_ hx
  intro z hz
  let j : a := ⟨z,hz⟩
  have hbj : lift j ∈ b := hcb (mem_image_of_mem _ (mem_univ j))
  obtain ⟨i,hi⟩ : lift j ∈ Set.range (b.orderEmbOfFin hb) := by
    simpa [Finset.range_orderEmbOfFin] using hbj
  exact ⟨i,by change p (b.orderEmbOfFin hb i) = z; rw [hi]; exact hl' j⟩

private theorem perm_orient {d : ℕ} {I : Type*} (p : I → Point d) (t : Fin (d+1) → I)
    (e : Equiv.Perm (Fin (d+1))) :
    orient p (t ∘ e) = ((Equiv.Perm.sign e : ℤ) : ℝ) * orient p t :=
  Matrix.det_permute' e (augmented (p ∘ t))

theorem same_on_injections {d : ℕ} {I : Type*} [LinearOrder I] (p q : I → Point d)
    (H : ∀ t : Fin (d+1) → I, StrictMono t → 0 < orient p t * orient q t)
    (t : Fin (d+1) → I) (ht : Function.Injective t) : 0 < orient p t * orient q t := by
  classical
  let s := Finset.univ.image t
  have hs : s.card = d+1 := by simp [s,card_image_of_injective _ ht]
  let f (j : Fin (d+1)) : s := ⟨t j,mem_image_of_mem _ (mem_univ _)⟩
  have hf : Function.Bijective f := by
    refine ⟨fun _ _ he => ht (congrArg Subtype.val he), fun j => ?_⟩
    obtain ⟨u,_,hu⟩ := mem_image.mp j.property
    exact ⟨u,Subtype.ext hu⟩
  let e := (s.orderIsoOfFin hs).toEquiv.trans (Equiv.ofBijective f hf).symm
  have he (j : Fin (d+1)) : t (e j) = s.orderEmbOfFin hs j :=
    congrArg Subtype.val ((Equiv.ofBijective f hf).apply_symm_apply ((s.orderIsoOfFin hs) j))
  have hm : StrictMono (t ∘ e) := by
    intro i j hij
    simpa [Function.comp_def,he] using (s.orderEmbOfFin hs).strictMono hij
  have h := H _ hm
  rw [perm_orient, perm_orient] at h
  have hs' : 0 < (((Equiv.Perm.sign e : ℤ) : ℝ)^2)*(orient p t * orient q t) := by
    convert h using 1; ring
  exact pos_of_mul_pos_right hs' (sq_nonneg _)

/-- The determinant signs on the increasing tuples suffice to transfer membership in the
convex hull of any finite selection of at least d+1 points excluding the query index. -/
theorem hull_membership {d : ℕ} {I : Type*} [LinearOrder I] [Fintype I] (p q : I → Point d)
    (H : ∀ t : Fin (d+1) → I, StrictMono t → 0 < orient p t * orient q t)
    (s : Finset I) (v : I) (hv : v ∉ s) (hs : d+1 ≤ s.card) :
    p v ∈ convexHull ℝ (p '' (s : Set I)) ↔ q v ∈ convexHull ℝ (q '' (s : Set I)) := by
  classical
  suffices h : ∀ (u w : I → Point d),
      (∀ t : Fin (d+1) → I, StrictMono t → 0 < orient u t * orient w t) →
      u v ∈ convexHull ℝ (u '' (s : Set I)) → w v ∈ convexHull ℝ (w '' (s : Set I)) from
    ⟨h p q H,h q p (fun t ht => by simpa [mul_comm] using H t ht)⟩
  intro u w HH hx
  obtain ⟨t,ht,hw⟩ := small_witness u s _ hs hx
  have hbase := HH _ t.strictMono
  have hdu : orient u t ≠ 0 := left_ne_zero_of_mul (ne_of_gt hbase)
  have hdw : orient w t ≠ 0 := right_ne_zero_of_mul (ne_of_gt hbase)
  have hsub : Set.range (w ∘ t) ⊆ w '' (s : Set I) := by
    rintro _ ⟨j,rfl⟩
    exact ⟨t j,ht j,rfl⟩
  refine convexHull_mono (𝕜 := ℝ) hsub ?_
  apply (mem_simplex_iff _ _ hdw).mpr
  have hw' := (mem_simplex_iff _ _ hdu).mp hw
  intro i
  have hi : Function.Injective (Function.update (t : Fin (d+1) → I) i v) := by
    intro a b he
    by_cases ha : a=i <;> by_cases hb : b=i
    · exact ha.trans hb.symm
    · simp [Function.update,ha,hb] at he
      exact (hv (he ▸ ht b)).elim
    · simp [Function.update,ha,hb] at he
      exact (hv (he ▸ ht a)).elim
    · exact t.injective (by simpa [Function.update,ha,hb] using he)
  have hd := same_on_injections u w HH _ hi
  have hu (a : I → Point d) : Function.update (a ∘ t) i (a v) = a ∘ Function.update (t : Fin (d+1)→I) i v := by
    funext j
    by_cases h : j=i <;> simp [Function.update, h]
  have hn := hw' i
  rw [hu] at hn ⊢
  change 0 ≤ orient w (Function.update _ i v) * orient w t
  change 0 ≤ orient u (Function.update _ i v) * orient u t at hn
  rcases mul_pos_iff.mp hd with ⟨_,_⟩ | ⟨_,_⟩ <;>
    rcases mul_pos_iff.mp hbase with ⟨_,_⟩ | ⟨_,_⟩ <;> nlinarith

theorem same_vertices {m d : ℕ} (p q : Fin (m+1) → Point d) (hm : d+1 ≤ m)
    (H : ∀ t : Fin (d+1) → Fin (m+1), StrictMono t → 0 < orient p t * orient q t) :
    ConvexIndependent ℝ p ↔ ConvexIndependent ℝ q := by
  classical
  have criterion (a : Fin (m+1) → Point d) :
      ConvexIndependent ℝ a ↔ ∀ v, a v ∉ convexHull ℝ (a '' (↑(univ.erase v) : Set (Fin (m+1)))) := by
    constructor
    · intro h v hv
      exact (mem_erase.mp (h _ _ hv)).1 rfl
    · intro h s v hv
      by_contra hn
      apply h v (convexHull_mono (𝕜 := ℝ) (Set.image_mono (show s ⊆ (↑(Finset.univ.erase v) : Set _) from
        fun j hj => mem_erase.mpr ⟨fun he => hn (he ▸ hj),mem_univ j⟩)) hv)
  rw [criterion,criterion]
  apply forall_congr'
  intro v
  exact not_congr (hull_membership _ _ H _ _ (notMem_erase _ _) (by simpa using hm))

private def differencer (d : ℕ) : Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
  fun i j => Fin.cases (Pi.single 0 (1:ℝ)) (fun k => Pi.single k.succ 1 - Pi.single k.castSucc 1) j i

private theorem det_differencer (d : ℕ) : (differencer d).det = 1 := by
  have hu : (differencer d).IsUpperTriangular := by
    intro i j h
    induction j using Fin.cases with
    | zero =>
      have hn : i ≠ 0 := ne_of_gt h
      simp [differencer, hn]
    | succ k =>
      have h₁ : i ≠ k.succ := ne_of_gt h
      have h₂ : i ≠ k.castSucc := ne_of_gt (((Fin.castSucc_lt_succ : k.castSucc < k.succ)).trans h)
      simp [differencer, h₁,h₂]
  rw [Matrix.det_of_isUpperTriangular hu]
  apply prod_eq_one
  intro i _
  induction i using Fin.cases with
  | zero => simp [differencer]
  | succ k =>
    simp [differencer,((Fin.castSucc_lt_succ : k.castSucc < k.succ)).ne.symm]

private theorem difference_first {d : ℕ} (A : Matrix (Fin (d+1)) (Fin (d+1)) ℝ)
    (i : Fin (d+1)) : (A * differencer d) i 0 = A i 0 := by
  change (A i ⬝ᵥ Pi.single 0 1) = _
  exact dotProduct_single_one _ _

private theorem difference_succ {d : ℕ} (A : Matrix (Fin (d+1)) (Fin (d+1)) ℝ)
    (i : Fin (d+1)) (j : Fin d) : (A * differencer d) i j.succ = A i j.succ - A i j.castSucc := by
  change A i ⬝ᵥ (Pi.single j.succ 1 - Pi.single j.castSucc 1) = _
  rw [dotProduct_sub,dotProduct_single_one,dotProduct_single_one]

def differences {d : ℕ} (a : Fin (d+1) → Point d) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => a j.succ i - a j.castSucc i

theorem orient_differences {d : ℕ} {I : Type*} (p : I → Point d) (t : Fin (d+1) → I) :
    orient p t = (differences (p ∘ t)).det := by
  let A := augmented (p ∘ t)
  change A.det = _
  rw [← mul_one A.det, ← det_differencer d, ← Matrix.det_mul,
    Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have zero (j : Fin d) : (A*differencer d) 0 j.succ = 0 := by
    rw [difference_succ]
    simp [A,augmented,liftPoint]
  simp only [zero, mul_zero, zero_mul, sum_const_zero, add_zero, Fin.val_zero, pow_zero,
    difference_first, one_mul]
  change 1 * _ = _
  rw [one_mul]
  congr 1
  ext i j
  simp [Matrix.submatrix_apply, difference_succ, A, augmented, liftPoint, differences]

/-- Prefix sums in the same convention as HullCubes.positions. -/
def prefixPoint {m d : ℕ} (x : Fin m × Fin d → ℝ) (s : Fin (m+1)) (i : Fin d) : ℝ :=
  ∑ j : Fin m, if j.val < s.val then x (j,i) else 0

def blocks {m d : ℕ} (x : Fin m × Fin d → ℝ) (t : Fin (d+1) → Fin (m+1)) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i k => ∑ j : Fin m,
    if (t k.castSucc).val ≤ j.val ∧ j.val < (t k.succ).val then x (j,i) else 0

theorem orient_prefix {m d : ℕ} (x : Fin m × Fin d → ℝ) (t : Fin (d+1) → Fin (m+1))
    (ht : Monotone t) : orient (prefixPoint x) t = (blocks x t).det := by
  rw [orient_differences]
  congr 1
  ext i k
  change (∑ j : Fin m, if j.val < (t k.succ).val then x (j,i) else 0) -
    (∑ j : Fin m, if j.val < (t k.castSucc).val then x (j,i) else 0) = _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  have hle : (t k.castSucc).val ≤ (t k.succ).val := ht ((Fin.castSucc_lt_succ : k.castSucc < k.succ)).le
  by_cases h₁ : j.val < (t k.castSucc).val <;> by_cases h₂ : j.val < (t k.succ).val <;>
    simp_all [not_lt]
  omega

/-- In the borderline case of exactly d+1 points, a nonzero oriented volume
already certifies that every point is a vertex. -/
theorem simplex_vertices {d : ℕ} (p : Fin (d+1) → Point d) (hd : (augmented p).det ≠ 0) :
    ConvexIndependent ℝ p := by
  classical
  intro S v hv
  by_contra hn
  rw [Set.image_eq_range, convexHull_range_eq_exists_affineCombination] at hv
  obtain ⟨b,w,_,h₁,hx⟩ := hv
  rw [b.affineCombination_eq_linear_combination _ w h₁] at hx
  let z : Fin (d+1) → ℝ := ∑ k ∈ b, w k • Pi.single k.val 1
  have he : (augmented p).mulVec z = liftPoint (p v) := by
    simp only [z, Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_single_one]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [Finset.sum_apply, Matrix.col, augmented, liftPoint] using h₁
    · simpa [Finset.sum_apply, Matrix.col, augmented, liftPoint] using congrFun hx j
  have hh : z = Pi.single v 1 :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det (augmented p)).mpr
      (isUnit_iff_ne_zero.mpr hd)) (he.trans (Matrix.mulVec_single_one (augmented p) v).symm)
  have hz : z v = 0 := by
    simp only [z,Finset.sum_apply]
    apply sum_eq_zero
    intro k _
    have hn' : v ≠ k.val := fun h => hn (h ▸ k.property)
    simp [hn']
  have ho : z v = 1 := by rw [hh]; simp
  linarith

end HullOrientation
end

namespace HullDetBounds

open MeasureTheory Set Matrix
open scoped ENNReal
noncomputable section

abbrev Square (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
def uniform : Measure ℝ := volume.restrict (Ico 0 1)

instance : IsProbabilityMeasure uniform := ⟨by simp [uniform, Real.volume_Ico]⟩

def cube (d : ℕ) : Measure (Fin d → ℝ) := Measure.pi fun _ => uniform

instance (d : ℕ) : IsProbabilityMeasure (cube d) := by unfold cube; infer_instance

def perturbed {d : ℕ} (A : Square d) (v : Fin d → ℝ) := (A + diagonal v).det

theorem continuous_perturbed {d : ℕ} (A : Square d) : Continuous (perturbed A) :=
  (continuous_const.add continuous_id.matrix_diagonal).matrix_det

theorem affine_slab (a b e h : ℝ) (ha : a ≠ 0) (hw : e ≤ h*|a|) :
    uniform {t | |a*t+b| ≤ e} ≤ ENNReal.ofReal (2*h) := by
  let c := -b/a
  have hsub : {t | |a*t+b| ≤ e} ⊆ Icc (c-h) (c+h) := by
    intro t ht
    change |a*t+b| ≤ e at ht
    have he : (t-c)*a = a*t+b := by dsimp [c]; field_simp; ring
    have hab : |t-c| ≤ h := by
      apply (mul_le_mul_iff_of_pos_right (abs_pos.mpr ha)).mp
      rw [← abs_mul, he]
      exact ht.trans hw
    exact ⟨by linarith [(abs_le.mp hab).1], by linarith [(abs_le.mp hab).2]⟩
  calc
    _ ≤ volume (Icc (c-h) (c+h)) := (measure_mono hsub).trans (Measure.restrict_le_self _)
    _ = _ := by rw [Real.volume_Icc]; congr 1; ring

private def tail {d : ℕ} (A : Square (d+1)) : Square d := A.submatrix Fin.succ Fin.succ

/-- The coefficient of the first independent coordinate is the surviving minor. -/
theorem det_cons {d : ℕ} (A : Square (d+1)) (u : ℝ) (v : Fin d → ℝ) :
    perturbed A (Fin.cons u v) =
      perturbed (tail A) v * u + perturbed A (Fin.cons 0 v) := by
  let B (s : ℝ) : Square (d+1) := A + diagonal (Fin.cons s v)
  have hmin (j : Fin (d+1)) : (B u).submatrix Fin.succ j.succAbove =
      (B 0).submatrix Fin.succ j.succAbove := by
    ext i k
    simp [B, Matrix.submatrix_apply, diagonal_apply]
  have htail : (B 0).submatrix Fin.succ Fin.succ = tail A + diagonal v := by
    ext i j
    simp [B, tail, Matrix.submatrix_apply, diagonal_apply]
  have hrow (j : Fin d) : B u 0 j.succ = B 0 0 j.succ := by simp [B, (Fin.succ_ne_zero j).symm]
  change (B u).det = (tail A + diagonal v).det * u + (B 0).det
  rw [det_succ_row_zero (B u), det_succ_row_zero (B 0), Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [hmin, hrow, Fin.succAbove_zero, htail, Fin.val_zero, pow_zero, one_mul]
  have h00 (s : ℝ) : B s 0 0 = A 0 0 + s := by simp [B]
  have htailu : (B u).submatrix Fin.succ Fin.succ = tail A + diagonal v :=
    (hmin 0).trans htail
  rw [h00, h00, htailu]
  ring

private theorem step {d : ℕ} (A : Square (d+1)) (h : ℝ) (hh : 0<h) :
    cube (d+1) {w | |perturbed A w| ≤ h^(d+1)} ≤
      cube d {v | |perturbed (tail A) v| < h^d} + ENNReal.ofReal (2*h) := by
  let E := {w | |perturbed A w| ≤ h^(d+1)}
  let S := {v | |perturbed (tail A) v| < h^d}
  have hE : MeasurableSet E := measurableSet_le (continuous_perturbed A).abs.measurable measurable_const
  have hS : MeasurableSet S := measurableSet_lt (continuous_perturbed _).abs.measurable measurable_const
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0
  have he : MeasurePreserving e (cube (d+1)) (uniform.prod (cube d)) :=
    measurePreserving_piFinSuccAbove (fun _ => uniform) 0
  have heval (u : ℝ) (v : Fin d → ℝ) : e.symm (u,v) = Fin.cons u v := by
    exact Fin.insertNth_zero' u v
  change cube (d+1) E ≤ cube d S + _
  rw [← he.symm.measure_preimage hE.nullMeasurableSet,
    Measure.prod_apply_symm (e.symm.measurable hE)]
  calc
    _ ≤ ∫⁻ v, S.indicator (fun _ => (1:ℝ≥0∞)) v + ENNReal.ofReal (2*h) ∂cube d := by
      apply lintegral_mono
      intro v
      dsimp only
      by_cases hv : v ∈ S
      · rw [indicator_of_mem hv]
        exact (prob_le_one).trans le_self_add
      · rw [indicator_of_notMem hv, zero_add]
        change ¬ |perturbed (tail A) v| < h^d at hv
        have hc := le_of_not_gt hv
        have hn : perturbed (tail A) v ≠ 0 := abs_pos.mp ((pow_pos hh d).trans_le hc)
        have hpre : (fun u => (u,v)) ⁻¹' (e.symm ⁻¹' E) =
            {u | |perturbed (tail A) v * u + perturbed A (Fin.cons 0 v)| ≤ h^(d+1)} := by
          ext u; change (|perturbed A (e.symm (u,v))| ≤ _) ↔ _
          rw [heval, det_cons]
          rfl
        rw [hpre]
        apply affine_slab _ _ _ _ hn
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left hc hh.le
    _ = _ := by
      rw [lintegral_add_left (measurable_const.indicator hS), lintegral_indicator hS]
      simp

private theorem strict_bound (d : ℕ) (A : Square d) (h : ℝ) (hh : 0<h) :
    cube d {v | |perturbed A v| < h^d} ≤ ENNReal.ofReal (2*d*h) := by
  induction d with
  | zero =>
    have hfalse : {v | |perturbed A v| < h^0} = ∅ := by ext; simp [perturbed]
    rw [hfalse]; simp
  | succ d ih =>
    calc
      cube (d+1) {v | |perturbed A v| < h^(d+1)} ≤ cube (d+1) {v | |perturbed A v| ≤ h^(d+1)} :=
        measure_mono (fun z hz => (show |perturbed A z| < h^(d+1) from hz).le)
      _ ≤ _ := step A h hh
      _ ≤ ENNReal.ofReal (2*d*h) + ENNReal.ofReal (2*h) := add_le_add (ih (tail A)) le_rfl
      _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; push_cast; ring

theorem smallBall_diagonal {d : ℕ} (hd : 0<d) (A : Square d) (h : ℝ) (hh : 0<h) :
    cube d {v | |perturbed A v| ≤ h^d} ≤ ENNReal.ofReal (2*d*h) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  calc
    _ ≤ _ := step A h hh
    _ ≤ ENNReal.ofReal (2*k*h) + ENNReal.ofReal (2*h) := add_le_add (strict_bound k _ h hh) le_rfl
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; push_cast; ring

theorem smallBall_mixture {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ} (hd : 0 < d) (A : Ω → Square d) (hA : Measurable (fun w i j => A w i j)) (h : ℝ) (hh : 0 < h) :
    (μ.prod (cube d)) {z | |perturbed (A z.1) z.2| ≤ h^d} ≤ ENNReal.ofReal (2*d*h) := by
  have hc : Continuous (fun z : (Fin d → Fin d → ℝ) × (Fin d → ℝ) => perturbed (Matrix.of z.1) z.2) :=
    (continuous_fst.add continuous_snd.matrix_diagonal).matrix_det
  have he : MeasurableSet {z : Ω × (Fin d → ℝ) | |perturbed (A z.1) z.2| ≤ h^d} :=
    measurableSet_le (hc.abs.measurable.comp ((hA.comp measurable_fst).prodMk measurable_snd))
      measurable_const
  rw [Measure.prod_apply he]
  calc
    _ ≤ ∫⁻ _ : Ω, ENNReal.ofReal (2*d*h) ∂μ :=
      lintegral_mono (fun w => smallBall_diagonal hd (A w) h hh)
    _ = _ := by simp

def blockMatrix {τ : Type*} {d : ℕ} (blocks : Fin d → Finset τ)
    (u : τ × Fin d → ℝ) : Square d := Matrix.of fun i j => ∑ k ∈ blocks j, u (k,i)

def iid (ι : Type*) [Fintype ι] : Measure (ι → ℝ) := Measure.pi fun _ => uniform

instance (ι : Type*) [Fintype ι] : IsProbabilityMeasure (iid ι) := by unfold iid; infer_instance

theorem smallBall_blocks {τ : Type*} [Fintype τ] [DecidableEq τ] {d : ℕ} (hd : 0 < d)
    (blocks : Fin d → Finset τ) (pick : Fin d → τ)
    (hpick : ∀ i j, pick i ∈ blocks j ↔ i=j) (h : ℝ) (hh : 0 < h) :
    iid (τ × Fin d) {u | |(blockMatrix blocks u).det| ≤ h^d} ≤ ENNReal.ofReal (2*d*h) := by
  classical
  let P (a : τ × Fin d) := a.1 ≠ pick a.2
  let R := {a : τ × Fin d // P a}
  let K := {a : τ × Fin d // ¬P a}
  let ek : K ≃ Fin d := {
    toFun := fun a => a.val.2
    invFun := fun i => ⟨(pick i,i), by simp [P]⟩
    left_inv := fun a => Subtype.ext (Prod.ext (Classical.not_not.mp a.property).symm rfl)
    right_inv := fun _ => rfl }
  let split (u : τ × Fin d → ℝ) : (R → ℝ) × (Fin d → ℝ) :=
    (fun a => u a.val, fun i => u (pick i,i))
  have hs : MeasurePreserving split (iid (τ × Fin d)) ((iid R).prod (cube d)) := by
    have hek := measurePreserving_piCongrLeft (fun _ : Fin d => uniform) ek
    have hsp := measurePreserving_piEquivPiSubtypeProd (fun _ : τ × Fin d => uniform) P
    exact ((MeasurePreserving.id (iid R)).prod hek).comp hsp
  let rem (v : R → ℝ) : Square d := Matrix.of fun i j =>
    ∑ k ∈ blocks j, if hk : P (k,i) then v ⟨(k,i),hk⟩ else 0
  have hm : Measurable (fun v i j => rem v i j) := by
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    dsimp [rem]
    apply Finset.measurable_fun_sum
    intro k _
    by_cases hk : P (k,i)
    · simp only [dif_pos hk]; exact measurable_pi_apply _
    · simp only [dif_neg hk]; exact measurable_const
  have hb (u : τ × Fin d → ℝ) : blockMatrix blocks u =
      rem (split u).1 + diagonal (split u).2 := by
    ext i j
    have addSplit (k : τ) : u (k,i) =
        (if hk : P (k,i) then (split u).1 ⟨(k,i),hk⟩ else 0) +
        (if k=pick i then u (pick i,i) else 0) := by
      by_cases he : k=pick i <;> simp [split,P,he]
    change (∑ k ∈ blocks j, u (k,i)) = _ 
    rw [Finset.sum_congr rfl (fun k _ => addSplit k), Finset.sum_add_distrib,
      Finset.sum_ite_eq']
    simp [rem, Matrix.diagonal_apply, split, hpick i j]
  have hc : Continuous (fun z : (Fin d → Fin d → ℝ) × (Fin d → ℝ) =>
      perturbed (Matrix.of z.1) z.2) := (continuous_fst.add continuous_snd.matrix_diagonal).matrix_det
  let E := {z : (R → ℝ) × (Fin d → ℝ) | |perturbed (rem z.1) z.2| ≤ h^d}
  have hE : MeasurableSet E := measurableSet_le (hc.abs.measurable.comp
    ((hm.comp measurable_fst).prodMk measurable_snd)) measurable_const
  have he : {u | |(blockMatrix blocks u).det| ≤ h^d} = split ⁻¹' E := by
    ext u
    change (|(blockMatrix blocks u).det| ≤ _) ↔ _
    rw [hb]
    rfl
  rw [he, hs.measure_preimage hE.nullMeasurableSet]
  exact smallBall_mixture (iid R) hd rem hm h hh

def timeBlocks {m d : ℕ} (t : Fin (d+1) → Fin (m+1)) (j : Fin d) : Finset (Fin m) :=
  Finset.univ.filter (fun k => (t j.castSucc).val ≤ k.val ∧ k.val < (t j.succ).val)

theorem smallBall_times {m d : ℕ} (hd : 0 < d)
    (t : Fin (d+1) → Fin (m+1)) (ht : StrictMono t) (h : ℝ) (hh : 0 < h) :
    iid (Fin m × Fin d) {u | |(blockMatrix (timeBlocks t) u).det| ≤ h^d} ≤
      ENNReal.ofReal (2*d*h) := by
  have hnext (i : Fin d) : (t i.castSucc).val < (t i.succ).val := ht Fin.castSucc_lt_succ
  let pick (i : Fin d) : Fin m := ⟨(t i.castSucc).val, by
    have := hnext i; have := (t i.succ).isLt; omega⟩
  apply smallBall_blocks hd _ pick _ h hh
  intro i j
  simp only [timeBlocks, Finset.mem_filter, Finset.mem_univ, true_and, pick]
  constructor
  · rintro ⟨hlo,hhi⟩
    apply le_antisymm
    · by_contra! h
      have hj : j.succ ≤ i.castSucc := h
      have hq : (t j.succ).val ≤ (t i.castSucc).val := ht.monotone hj
      omega
    · by_contra! h
      have hq : (t i.castSucc).val < (t j.castSucc).val := ht (Fin.castSucc_lt_castSucc_iff.mpr h)
      omega
  · rintro rfl
    exact ⟨le_rfl, hnext _⟩

theorem smallBall_times_eps {m d : ℕ} (hd : 0 < d)
    (t : Fin (d+1) → Fin (m+1)) (ht : StrictMono t) (ε : ℝ) (hε : 0 < ε) :
    iid (Fin m × Fin d) {u | |(blockMatrix (timeBlocks t) u).det| ≤ ε} ≤
      ENNReal.ofReal (2*d*ε^(1/(d:ℝ))) := by
  have hw : (ε^(1/(d:ℝ)))^d = ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le, one_div_mul_cancel (Nat.cast_ne_zero.mpr hd.ne'),
      Real.rpow_one]
  simpa only [hw] using smallBall_times hd t ht (ε^(1/(d:ℝ))) (Real.rpow_pos_of_pos hε _)

theorem smallBall_family {m d : ℕ} (hd : 0 < d)
    (T : Finset (Fin (d+1) → Fin (m+1))) (hT : ∀ t ∈ T, StrictMono t) (ε : ℝ) (hε : 0 < ε) :
    iid (Fin m × Fin d) (⋃ t ∈ T, {u | |(blockMatrix (timeBlocks t) u).det| ≤ ε}) ≤
      T.card * ENNReal.ofReal (2*d*ε^(1/(d:ℝ))) := by
  apply (measure_biUnion_finset_le T _).trans
  simpa using (Finset.sum_le_sum (s := T) (fun t ht => smallBall_times_eps hd t (hT t ht) ε hε))

theorem null_singular_times {m d : ℕ} (hd : 0 < d)
    (t : Fin (d+1) → Fin (m+1)) (ht : StrictMono t) :
    iid (Fin m × Fin d) {u | (blockMatrix (timeBlocks t) u).det = 0} = 0 := by
  apply le_antisymm _ bot_le
  have hlim : Filter.Tendsto (fun s : ℝ => ENNReal.ofReal (2*d*s)) (nhdsWithin 0 (Ioi 0))
      (nhds 0) := by
    have hc : Continuous (fun s : ℝ => ENNReal.ofReal (2*d*s)) := ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with s hs
  apply le_trans _ (smallBall_times hd t ht s hs)
  apply measure_mono
  intro u hu
  change (blockMatrix (timeBlocks t) u).det = 0 at hu
  change |(blockMatrix (timeBlocks t) u).det| ≤ s^d
  rw [hu, abs_zero]
  exact pow_nonneg (le_of_lt hs) _

private theorem prod_error (d : ℕ) (f g : Fin d → ℝ) (M δ : ℝ) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hf : ∀ i, |f i| ≤ M) (hg : ∀ i, |g i| ≤ M) (he : ∀ i, |f i - g i| ≤ δ*M) :
    |(∏ i, f i) - ∏ i, g i| ≤ d*δ*M^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    let F := ∏ i : Fin d, f i.succ
    let G := ∏ i : Fin d, g i.succ
    have hF : |F| ≤ M^d := by
      dsimp [F]
      rw [Finset.abs_prod]
      simpa using (Finset.prod_le_prod (fun i _ => abs_nonneg (f i.succ)) (fun i _ =>
        hf i.succ) : (∏ i : Fin d, |f i.succ|) ≤ ∏ _ : Fin d, M)
    have hD : |F-G| ≤ d*δ*M^d := ih _ _ (fun i => hf i.succ) (fun i => hg i.succ)
      (fun i => he i.succ)
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    change |f 0*F-g 0*G| ≤ _
    calc
      _ = |(f 0-g 0)*F + g 0*(F-G)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ = |f 0-g 0| * |F| + |g 0| * |F-G| := by rw [abs_mul, abs_mul]
      _ ≤ (δ*M)*M^d + M*(d*δ*M^d) :=
        add_le_add (mul_le_mul (he 0) hF (abs_nonneg _) (by positivity))
          (mul_le_mul (hg 0) hD (abs_nonneg _) hM)
      _ = _ := by rw [pow_succ]; push_cast; ring

/-- Entrywise relative-to-scale errors accumulate along the Leibniz expansion. -/
theorem det_error {d : ℕ} (A B : Square d) (M δ : ℝ) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hA : ∀ i j, |A i j| ≤ M) (hB : ∀ i j, |B i j| ≤ M)
    (he : ∀ i j, |A i j-B i j| ≤ δ*M) :
    |A.det-B.det| ≤ d.factorial * d * δ * M^d := by
  classical
  simp only [Matrix.det_apply', ← Finset.sum_sub_distrib, ← mul_sub]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin d), d*δ*M^d := by
      apply Finset.sum_le_sum
      intro σ _
      rw [abs_mul, abs_unit_intCast, one_mul]
      exact prod_error d _ _ M δ hM hδ (fun i => hA _ _) (fun i => hB _ _) (fun i => he _ _)
    _ = _ := by simp [Fintype.card_perm]; ring

theorem block_det_error {m d : ℕ} (blocks : Fin d → Finset (Fin m)) (u v : Fin m × Fin d → ℝ)
    (δ : ℝ) (hδ : 0 ≤ δ) (hu : ∀ p, |u p| ≤ 1) (hv : ∀ p, |v p| ≤ 1)
    (he : ∀ p, |u p-v p| ≤ δ) :
    |(blockMatrix blocks u).det - (blockMatrix blocks v).det| ≤ d.factorial*d*δ*(m:ℝ)^d := by
  have hsum (S : Finset (Fin m)) (f : Fin m → ℝ) (c : ℝ) (hc : 0 ≤ c)
      (hf : ∀ i, |f i| ≤ c) : |∑ i ∈ S, f i| ≤ c*m := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ ∈ S, c := Finset.sum_le_sum (fun i _ => hf i)
      _ ≤ _ := by
        have hcard : S.card ≤ m := (Finset.card_le_univ S).trans_eq (Fintype.card_fin m)
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [mul_comm c]
        gcongr
  apply det_error _ _ m δ (by positivity) hδ
  · intro i j
    simpa [blockMatrix] using hsum (blocks j) (fun k => u (k,i)) 1 zero_le_one (fun k => hu _)
  · intro i j
    simpa [blockMatrix] using hsum (blocks j) (fun k => v (k,i)) 1 zero_le_one (fun k => hv _)
  · intro i j
    simpa [blockMatrix, Finset.sum_sub_distrib] using
      hsum (blocks j) (fun k => u (k,i)-v (k,i)) δ hδ (fun k => he _)

end

end HullDetBounds

namespace HullGridLaw

open Set Finset MeasureTheory
open scoped ENNReal
noncomputable section
variable {ι : Type*} {K : ℕ}

def rounded (K : ℕ) (x : ι → ℝ) (i : ι) : ℝ := (⌊x i * K⌋₊ : ℝ)/K


theorem rounded_measurable (K : ℕ) : Measurable (rounded (ι:=ι) K) := by
  apply measurable_pi_lambda
  intro i
  unfold rounded
  fun_prop

theorem corner_mem_cell (hK : 0<K) (a : ι → Fin K) : corner a ∈ HullCubes.cell a := by
  intro i _
  have hp : 0 < (K:ℝ) := by exact_mod_cast hK
  exact ⟨le_rfl,(div_lt_div_iff_of_pos_right hp).mpr (by linarith)⟩

theorem corner_mem_cube (hK : 0<K) (a : ι → Fin K) : corner a ∈ HullCubes.cube ι :=
  HullCubes.cell_cube hK a (corner_mem_cell hK a)

theorem rounded_eq_corner {a : ι → Fin K} {x : ι → ℝ} (hK : 0<K) (hx : x ∈ HullCubes.cell a) :
    rounded K x = corner a := by
  funext i
  have hi := hx i (Set.mem_univ i)
  have hp : 0 < (K:ℝ) := by exact_mod_cast hK
  have hlo := (div_le_iff₀ hp).mp hi.1
  have hhi := (lt_div_iff₀ hp).mp hi.2
  have hf : ⌊x i*K⌋₊ = (a i).val := Nat.floor_eq_on_Ico _ _ ⟨hlo,hhi⟩
  simp [rounded,corner,hf]

theorem rounded_mem_cube {x : ι → ℝ} (hK : 0<K) (hx : x ∈ HullCubes.cube ι) :
    rounded K x ∈ HullCubes.cube ι := by
  obtain ⟨a,ha⟩ := HullCubes.locate K hK hx
  rw [rounded_eq_corner hK ha]
  exact corner_mem_cube hK a

theorem rounded_dist {x : ι → ℝ} (hK : 0<K) (hx : x ∈ HullCubes.cube ι) (i : ι) :
    0 ≤ x i - rounded K x i ∧ x i - rounded K x i < 1/(K:ℝ) := by
  obtain ⟨a,ha⟩ := HullCubes.locate K hK hx
  rw [rounded_eq_corner hK ha]
  have hi := ha i (Set.mem_univ i)
  change 0 ≤ x i - (a i).val/(K:ℝ) ∧ x i - (a i).val/K < 1/K
  refine ⟨sub_nonneg.mpr hi.1, ?_⟩
  have hh : ((a i).val+1:ℝ)/K = (a i).val/K + 1/K := add_div ..
  have hu := hi.2
  change x i < ((a i).val+1:ℝ)/K at hu
  rw [hh] at hu
  linarith

theorem rounded_error {x : ι → ℝ} (hK : 0<K) (hx : x ∈ HullCubes.cube ι) (i : ι) :
    |x i - rounded K x i| ≤ 1/(K:ℝ) := by
  obtain ⟨hh,hh'⟩ := rounded_dist hK hx i
  simpa [abs_of_nonneg hh] using hh'.le



theorem rounded_cells [Fintype ι] (E : Set (ι → ℝ)) (hK : 0<K) :
    HullCubes.cube ι ∩ {x | rounded K x ∈ E} = ⋃ a ∈ gridPoints K E, HullCubes.cell a := by
  classical
  ext x
  constructor
  · rintro ⟨hx,he⟩
    obtain ⟨a,ha⟩ := HullCubes.locate K hK hx
    exact Set.mem_iUnion₂.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,(rounded_eq_corner hK ha) ▸ he⟩,ha⟩
  · intro h
    obtain ⟨a,he,ha⟩ := Set.mem_iUnion₂.mp h
    refine ⟨HullCubes.cell_cube hK a ha, ?_⟩
    change rounded K x ∈ E
    rw [rounded_eq_corner hK ha]
    exact (mem_filter.mp he).2

theorem rounded_volume [Fintype ι] (E : Set (ι → ℝ)) (hK : 0<K) :
    volume (HullCubes.cube ι ∩ {x | rounded K x ∈ E}) =
      (gridPoints K E).card * ENNReal.ofReal (1/(K:ℝ)) ^ Fintype.card ι := by
  classical
  rw [rounded_cells E hK,measure_biUnion_finset]
  · simp [HullCubes.cell_volume _ hK]
  · intro _ _ _ _ h
    exact HullCubes.cell_disjoint hK h
  · intro _ _
    exact MeasurableSet.univ_pi fun _ => measurableSet_Ico

def roundedProbability (m d K : ℕ) : ℝ≥0∞ :=
  volume (HullCubes.cube (Fin m × Fin d) ∩ {x : HullCubes.Input m d | HullCubes.Good (rounded K x)})

theorem rounded_count (m d : ℕ) {K : ℕ} (hK : 0<K) :
    roundedProbability m d K = (gridPoints K {x : HullCubes.Input m d | HullCubes.Good x}).card *
      ENNReal.ofReal (1/(K:ℝ))^(m*d) := by
  simpa [roundedProbability] using rounded_volume {x : HullCubes.Input m d | HullCubes.Good x} hK

theorem rounded_count_real (m d : ℕ) {K : ℕ} (hK : 0<K) :
    (roundedProbability m d K).toReal =
      (gridPoints K {x : HullCubes.Input m d | HullCubes.Good x}).card / (K:ℝ)^(m*d) := by
  rw [rounded_count m d hK, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
  simp [div_eq_mul_inv]

end
end HullGridLaw

namespace HullGridBound

open MeasureTheory Set HullCubes HullDetBounds HullGridLaw
open scoped ENNReal symmDiff
noncomputable section





def tuples (m d : ℕ) : Finset (Fin (d+1) → Fin (m+1)) := by
  classical exact Finset.univ.filter StrictMono

private theorem tuples_le (m d : ℕ) : (tuples m d).card ≤ (m+1).choose (d+1) := by
  classical
  let f (t : Fin (d+1) → Fin (m+1)) := Finset.univ.image t
  let S := (Finset.univ : Finset (Fin (m+1))).powersetCard (d+1)
  have hsub : (tuples m d).card ≤ S.card := by
    apply Finset.card_le_card_of_injOn f
    · intro t ht
      have hin : StrictMono t := (Finset.mem_filter.mp ht).2
      simp [S, f, Finset.card_image_of_injective _ hin.injective]
    · intro t ht q hq hf
      have ht' : StrictMono t := (Finset.mem_filter.mp ht).2
      have hq' : StrictMono q := (Finset.mem_filter.mp hq).2
      apply (ht'.range_inj hq').mp
      simpa [f] using congrArg (fun a : Finset (Fin (m+1)) => (a : Set (Fin (m+1)))) hf
  simpa [S, Finset.card_powersetCard] using hsub

private theorem block_orientation {m d : ℕ} (u : Input m d) (t : Fin (d+1) → Fin (m+1))
    (ht : StrictMono t) : HullOrientation.orient (positions u) t = (blockMatrix (timeBlocks t) u).det := by
  rw [show positions u = HullOrientation.prefixPoint u by rfl, HullOrientation.orient_prefix _ _ ht.monotone]
  congr 1
  ext i j
  simp [HullOrientation.blocks, blockMatrix, timeBlocks, Finset.sum_filter]

private theorem stable {m d K : ℕ} (hK : 0 < K) (hm : d ≤ m) (x : Input m d) (hx : x ∈ HullCubes.cube _)
    (H : ∀ t : Fin (d+1) → Fin (m+1), StrictMono t →
      radius m d K < |(blockMatrix (timeBlocks t) x).det|) :
    Good x ↔ Good (rounded K x) := by
  have hsign (t : Fin (d+1) → Fin (m+1)) (ht : StrictMono t) :
      0 < HullOrientation.orient (positions x) t * HullOrientation.orient (positions (rounded K x)) t := by
    rw [block_orientation _ _ ht, block_orientation _ _ ht]
    have hu (z : Input m d) (hz : z ∈ HullCubes.cube _) (p) : |z p| ≤ 1 := by
      have hp := hz p (Set.mem_univ p)
      exact (abs_of_nonneg hp.1).le.trans (by exact hp.2.le)
    have he := block_det_error (timeBlocks t) x (rounded K x) (1/(K:ℝ)) (by positivity)
      (hu x hx) (hu _ (rounded_mem_cube hK hx)) (rounded_error hK hx)
    change |(blockMatrix (timeBlocks t) x).det - (blockMatrix (timeBlocks t) (rounded K x)).det| ≤
      radius m d K at he
    have hh := H t ht
    let a := (blockMatrix (timeBlocks t) x).det
    let b := (blockMatrix (timeBlocks t) (rounded K x)).det
    change 0 < a*b
    change radius m d K < |a| at hh
    change |a-b| ≤ radius m d K at he
    have h₁ := (abs_le.mp he).1
    have h₂ := (abs_le.mp he).2
    rcases lt_or_ge a 0 with ha | ha
    · rw [abs_of_neg ha] at hh
      exact mul_pos_of_neg_of_neg ha (by linarith)
    · rw [abs_of_nonneg ha] at hh
      exact mul_pos (by linarith [(abs_nonneg (a-b))]) (by linarith)
  rcases hm.eq_or_lt with rfl | hlt
  · have hh := hsign id strictMono_id
    change 0 < (HullOrientation.augmented (positions x)).det *
      (HullOrientation.augmented (positions (rounded K x))).det at hh
    exact iff_of_true (HullOrientation.simplex_vertices _ (left_ne_zero_of_mul hh.ne'))
      (HullOrientation.simplex_vertices _ (right_ne_zero_of_mul hh.ne'))
  · exact HullOrientation.same_vertices _ _ hlt hsign

def original (m d : ℕ) := HullCubes.cube _ ∩ {x : Input m d | Good x}
def discrete (m d K : ℕ) := HullCubes.cube _ ∩ {x : Input m d | Good (rounded K x)}

/-- Probability that rounding the same realization changes its all-vertices answer. -/
theorem mismatch {m d K : ℕ} (hd : 0 < d) (hm : d ≤ m) (hK : 0 < K) :
    iid (Fin m × Fin d) (original m d ∆ discrete m d K) ≤ ENNReal.ofReal (error m d K) := by
  classical
  have hm' : 0 < m := hd.trans_le hm
  have hr : 0 < radius m d K := by unfold radius; positivity
  have hsub : original m d ∆ discrete m d K ⊆
      ⋃ t ∈ tuples m d, {x | |(blockMatrix (timeBlocks t) x).det| ≤ radius m d K} := by
    intro x hx
    have hx' := Set.mem_symmDiff.mp hx
    have hc : x ∈ HullCubes.cube _ := hx'.elim (fun H => H.1.1) (fun H => H.1.1)
    have hn : ¬(Good x ↔ Good (rounded K x)) := by
      intro HH
      rcases hx' with h | h
      · exact h.2 ⟨hc, HH.mp h.1.2⟩
      · exact h.2 ⟨hc, HH.mpr h.1.2⟩
    by_contra hz
    apply hn (stable hK hm x hc ?_)
    intro t ht
    by_contra! hsmall
    apply hz
    exact mem_iUnion.mpr ⟨t, mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ t,ht⟩,hsmall⟩⟩
  apply (measure_mono hsub).trans
  apply (smallBall_family hd (tuples m d) (fun t ht => (Finset.mem_filter.mp ht).2) _ hr).trans
  rw [error, ENNReal.ofReal_mul (Nat.cast_nonneg ((m+1).choose (d+1))), ENNReal.ofReal_natCast]
  gcongr
  exact tuples_le m d

private theorem iid_on_cube {ι : Type*} [Fintype ι] (S : Set (ι → ℝ)) (hS : MeasurableSet S) :
    iid ι (HullCubes.cube _ ∩ S) = volume (HullCubes.cube _ ∩ S) := by
  have hi : iid ι = volume.restrict (HullCubes.cube ι) :=
    (Measure.restrict_pi_pi (fun _ : ι => (volume : Measure ℝ)) (fun _ => Ico 0 1)).symm
  have hc : MeasurableSet (HullCubes.cube ι) := MeasurableSet.univ_pi (fun _ => measurableSet_Ico)
  rw [hi, Measure.restrict_apply (hc.inter hS), Set.inter_eq_left.mpr Set.inter_subset_left]

private theorem discrepancy {m d K : ℕ} {c : ℝ} (hc₀ : 0 ≤ c)
    (hbound : iid (Fin m × Fin d) (original m d ∆ discrete m d K) ≤ ENNReal.ofReal c) :
    |(HullCubes.probability m d).toReal - (roundedProbability m d K).toReal| ≤ c := by
  let μ := iid (Fin m × Fin d)
  have hg := (good_open m d).measurableSet
  have hq : MeasurableSet {x : Input m d | Good (rounded K x)} := rounded_measurable K hg
  have hc : MeasurableSet (HullCubes.cube (Fin m × Fin d)) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Ico)
  have hs := abs_measureReal_sub_le_measureReal_symmDiff (μ := μ) (hc.inter hg).nullMeasurableSet
    (hc.inter hq).nullMeasurableSet
  change |μ.real (original m d) - μ.real (discrete m d K)| ≤ μ.real _ at hs
  have horig : μ (original m d) = HullCubes.probability m d := iid_on_cube _ hg
  have hdisc : μ (discrete m d K) = roundedProbability m d K := iid_on_cube _ hq
  rw [Measure.real, Measure.real, horig, hdisc] at hs
  apply hs.trans
  apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans
  rw [ENNReal.toReal_ofReal hc₀]

theorem probability_error {m d K : ℕ} (hd : 0 < d) (hm : d ≤ m) (hK : 0 < K) :
    |(HullCubes.probability m d).toReal - (roundedProbability m d K).toReal| ≤ error m d K :=
  discrepancy (by unfold error radius; positivity) (mismatch hd hm hK)

theorem count_error {m d K : ℕ} (hd : 0 < d) (hm : d ≤ m) (hK : 0 < K) :
    |(HullCubes.probability m d).toReal -
      (gridPoints K {x : Input m d | Good x}).card/(K:ℝ)^(m*d)| ≤ error m d K := by
  rw [← rounded_count_real _ _ hK]
  exact probability_error hd hm hK


def project {m d : ℕ} (hmd : m ≤ d) (x : Input m d) : Input m m :=
  fun p => x (p.1, Fin.castLE hmd p.2)

private theorem project_preserving {m d : ℕ} (hmd : m ≤ d) :
    MeasurePreserving (project hmd) (iid (Fin m × Fin d)) (iid (Fin m × Fin m)) := by
  let g (p : Fin m × Fin m) := (p.1, Fin.castLE hmd p.2)
  have hin : Function.Injective g := by
    rintro ⟨a,b⟩ ⟨c,e⟩ hh
    simpa [g] using hh
  have hi : ProbabilityTheory.iIndepFun (fun i (x : Input m d) => x i) (iid _) :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hsub := ProbabilityTheory.iIndepFun.precomp hin hi
  refine ⟨measurable_pi_lambda _ (fun i => measurable_pi_apply (g i)), ?_⟩
  calc
    _ = Measure.pi (fun i => (iid _).map (Function.eval (g i))) :=
      hsub.map_fun_eq_pi_map (fun i => (measurable_pi_apply (g i)).aemeasurable)
    _ = _ := by unfold iid; simp_rw [(measurePreserving_eval (fun _ => uniform) _).map_eq]

private theorem good_of_projection {m d : ℕ} (hmd : m ≤ d) (x : Input m d)
    (H : Good (project hmd x)) : Good x := by
  let L : (Fin d → ℝ) →ₗ[ℝ] (Fin m → ℝ) := {
    toFun := fun y i => y (Fin.castLE hmd i)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  intro s i hi
  apply H s i
  have hc : L (positions x i) ∈ L '' convexHull ℝ (positions x '' s) := ⟨_, hi, rfl⟩
  rw [L.image_convexHull, Set.image_image] at hc
  exact hc

private def projectedDet {m : ℕ} (z : Input m m) :=
  (blockMatrix (timeBlocks (id : Fin (m+1) → Fin (m+1))) z).det

private theorem projected_cont (m : ℕ) : Continuous (@projectedDet m) := by
  unfold projectedDet
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  change Continuous (fun z : Input m m => ∑ k ∈ timeBlocks (id : Fin (m+1) → Fin (m+1)) j, z (k,i))
  fun_prop

private theorem good_of_projectedDet {m d : ℕ} (hmd : m ≤ d) (x : Input m d)
    (H : projectedDet (project hmd x) ≠ 0) : Good x := by
  apply good_of_projection hmd x
  apply HullOrientation.simplex_vertices
  change HullOrientation.orient (positions (project hmd x)) id ≠ 0
  rw [block_orientation _ id strictMono_id]
  exact H

/-- At most d independent increments give an affine simplex almost surely. -/
theorem high_probability_one {m d : ℕ} (hm : 0 < m) (hmd : m ≤ d) :
    HullCubes.probability m d = 1 := by
  let μ := iid (Fin m × Fin d)
  have hb : μ {x | projectedDet (project hmd x) = 0} = 0 := by
    have hs : MeasurableSet {z | @projectedDet m z = 0} := (isClosed_eq (projected_cont m) continuous_const).measurableSet
    exact ((project_preserving hmd).measure_preimage hs.nullMeasurableSet).trans
      (null_singular_times hm id strictMono_id)
  have hg : ∀ᵐ x ∂μ, Good x :=
    (ae_iff.mpr (by simpa only [not_not] using hb) : ∀ᵐ x ∂μ, projectedDet (project hmd x) ≠ 0).mono
      (fun x hx => good_of_projectedDet hmd x hx)
  have he : {x | Good x} =ᵐ[μ] Set.univ := by
    filter_upwards [hg] with x hx
    exact propext (iff_of_true hx (Set.mem_univ x))
  have hh : μ {x | Good x} = 1 := (measure_congr he).trans (measure_univ (μ := μ))
  have hi : μ = volume.restrict (HullCubes.cube (Fin m × Fin d)) :=
    (Measure.restrict_pi_pi (fun _ : Fin m × Fin d => (volume : Measure ℝ)) (fun _ => Ico 0 1)).symm
  rw [hi, Measure.restrict_apply (good_open m d).measurableSet, Set.inter_comm] at hh
  exact hh

theorem high_mismatch {m d K : ℕ} (hm : 0 < m) (hmd : m ≤ d) (hK : 0 < K) :
    iid (Fin m × Fin d) (original m d ∆ discrete m d K) ≤ ENNReal.ofReal (error m m K) := by
  let S := {z : Input m m | |projectedDet z| ≤ radius m m K}
  have hS : MeasurableSet S := measurableSet_le (projected_cont m).abs.measurable measurable_const
  have hr : 0 < radius m m K := by unfold radius; positivity
  have hs : original m d ∆ discrete m d K ⊆ project hmd ⁻¹' S := by
    intro x hx
    have h := Set.mem_symmDiff.mp hx
    have hc : x ∈ HullCubes.cube _ := h.elim (fun H => H.1.1) (fun H => H.1.1)
    have hu (y : Input m d) (hy : y ∈ HullCubes.cube _) (p) : |project hmd y p| ≤ 1 := by
      have ha := hy (p.1,Fin.castLE hmd p.2) (Set.mem_univ _)
      exact (abs_of_nonneg ha.1).le.trans ha.2.le
    have he : |projectedDet (project hmd x) - projectedDet (project hmd (rounded K x))| ≤
        radius m m K := block_det_error _ _ _ _ (by positivity) (hu _ hc)
          (hu _ (rounded_mem_cube hK hc)) (fun p => rounded_error hK hc (p.1,Fin.castLE hmd p.2))
    change |projectedDet (project hmd x)| ≤ radius m m K
    by_contra! hh
    have h₁ := good_of_projectedDet hmd x (abs_pos.mp (hr.trans hh))
    have h₂ := good_of_projectedDet hmd (rounded K x) (fun hz => by
      rw [hz, sub_zero] at he; linarith)
    rcases h with H | H
    · exact H.2 ⟨hc,h₂⟩
    · exact H.2 ⟨hc,h₁⟩
  apply (measure_mono hs).trans
  rw [(project_preserving hmd).measure_preimage hS.nullMeasurableSet]
  simpa [error, S, projectedDet] using smallBall_times_eps (m := m) hm id strictMono_id _ hr

/-- One certified finite sum for every pair of positive dimensions and lengths. -/
theorem count_error_all {m d K : ℕ} (hm : 0 < m) (hd : 0 < d) (hK : 0 < K) :
    |(HullCubes.probability m d).toReal -
      (gridPoints K {x : Input m d | Good x}).card/(K:ℝ)^(m*d)| ≤ error m (min d m) K := by
  rcases le_total d m with h | h
  · simpa [min_eq_left h] using count_error hd h hK
  · rw [min_eq_right h, ← rounded_count_real _ _ hK]
    exact discrepancy (by unfold error radius; positivity) (high_mismatch hm h hK)



open Filter
open scoped Topology

theorem error_vanishes (m d : ℕ) (hd : 0 < d) :
    Tendsto (error m d) atTop (𝓝 0) := by
  have hv : Tendsto (fun K : ℕ => 1/(K:ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hr : Tendsto (radius m d) atTop (𝓝 0) := by
    change Tendsto (fun K : ℕ => (d.factorial:ℝ)*d*(1/(K:ℝ))*(m:ℝ)^d) atTop (𝓝 0)
    simpa only [mul_zero,zero_mul] using (hv.const_mul ((d.factorial:ℝ)*d)).mul_const ((m:ℝ)^d)
  have hpow : (0:ℝ) < 1/d := by positivity
  have hz := ((Real.continuous_rpow_const hpow.le).continuousAt (x := 0)).tendsto.comp hr
  have hz' : Tendsto (fun K => (radius m d K)^(1/(d:ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow hpow.ne'] using hz
  change Tendsto (fun K => ((m+1).choose (d+1):ℝ)*(2*(d:ℝ)*(radius m d K)^(1/(d:ℝ)))) atTop (𝓝 0)
  simpa only [mul_zero] using (hz'.const_mul (2*(d:ℝ))).const_mul ((m+1).choose (d+1) : ℝ)

theorem count_tendsto {m d : ℕ} (hm : 0 < m) (hd : 0 < d) :
    Tendsto (fun K : ℕ =>
      (gridPoints K {x : Input m d | Good x}).card/(K:ℝ)^(m*d)) atTop
        (𝓝 (HullCubes.probability m d).toReal) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ (error_vanishes m _ (lt_min hd hm))
  filter_upwards [eventually_ge_atTop (1:ℕ)] with K hK
  simpa only [Real.dist_eq, abs_sub_comm] using count_error_all hm hd hK

end
end HullGridBound

noncomputable section

namespace HullPlanarRate
open Filter Set MeasureTheory Finset
open scoped Topology ENNReal

/-- The number of increments is m; the translated walk has m+1 points. -/


private theorem log_factorial_estimate {m : ℕ} (hm : 0 < m) :
    (m:ℝ)*Real.log m - m ≤ Real.log (m.factorial:ℝ) ∧
    Real.log (m.factorial:ℝ) ≤ (m:ℝ)*Real.log m := by
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hf : 0 < (m.factorial:ℝ) := by positivity
  have hl := Real.log_le_log (div_pos (pow_pos hm' m) hf)
    (Real.pow_div_factorial_le_exp (m:ℝ) hm'.le m)
  rw [Real.log_div (by positivity) hf.ne',Real.log_pow,Real.log_exp] at hl
  have hu := Real.log_le_log hf (show (m.factorial:ℝ) ≤ (m:ℝ)^m by exact_mod_cast m.factorial_le_pow)
  rw [Real.log_pow] at hu
  exact ⟨by linarith,hu⟩

theorem log_bounds {m : ℕ} (hm : 0 < m) {p : ℝ}
    (hl : 1/(m.factorial:ℝ) ≤ p) (hu : p ≤ valtrUpper m) :
    -(m:ℝ)*Real.log m ≤ Real.log p ∧
    Real.log p ≤ -(m:ℝ)*Real.log m+(3+4*Real.log 2)*m := by
  have hf : 0 < (m.factorial:ℝ) := by positivity
  have hp : 0 < p := lt_of_lt_of_le (by positivity) hl
  have hc : 0 < ((2*(m-1)).choose (m-1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show m-1 ≤ 2*(m-1) by omega)
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hlow := Real.log_le_log (show 0 < 1/(m.factorial:ℝ) by positivity) hl
  rw [one_div,Real.log_inv] at hlow
  have hhi := Real.log_le_log hp hu
  rw [valtrUpper,Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow] at hhi
  have cb : ((2*(m-1)).choose (m-1) : ℝ) ≤ (2:ℝ)^(2*m) := by
    exact_mod_cast le_trans (Nat.choose_le_two_pow _ _) (Nat.pow_le_pow_right (by decide) (by omega))
  have hcl := Real.log_le_log hc cb
  rw [Real.log_pow] at hcl
  obtain ⟨hfa,hfb⟩ := log_factorial_estimate hm
  push_cast at hhi hcl
  constructor <;> linarith

theorem log_rate (p : ℕ → ℝ) (hlo : ∀ᶠ m in atTop, 1/(m.factorial:ℝ) ≤ p m)
    (hup : ∀ᶠ m in atTop, p m ≤ valtrUpper m) :
    Tendsto (fun m : ℕ => Real.log (p m) / ((m:ℝ)*Real.log m)) atTop (𝓝 (-1)) := by
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hz : Tendsto (fun m : ℕ => (3+4*Real.log 2)/Real.log m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ : ℕ => (-1:ℝ))
    (h:=fun m : ℕ => -1+(3+4*Real.log 2)/Real.log m) tendsto_const_nhds
    (by simpa using tendsto_const_nhds.add hz)
  · filter_upwards [hlo,hup, eventually_ge_atTop 2] with m hl hu hm
    have hm' : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
    rw [le_div_iff₀ (mul_pos (by positivity) (Real.log_pos hm'))]
    linarith [(log_bounds (by omega : 0 < m) hl hu).1]
  · filter_upwards [hlo,hup,eventually_ge_atTop 2] with m hl hu hm
    have hm' : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
    have hlogpos := Real.log_pos hm'
    rw [div_le_iff₀ (mul_pos (by positivity) hlogpos)]
    calc
      _ ≤ _ := (log_bounds (by omega : 0 < m) hl hu).2
      _ = _ := by field_simp







def prefixMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => if j ≤ i then (m:ℝ)⁻¹ else 0

def prefixMap (m : ℕ) : Walk m →ₗ[ℝ] Walk m :=
  (prefixMatrix m).toLin'.prodMap (prefixMatrix m).toLin'

theorem prefix_det (m : ℕ) : LinearMap.det (prefixMap m) = ((m:ℝ)⁻¹)^(2*m) := by
  have h : (prefixMatrix m).IsLowerTriangular := by
    intro i j hij
    simp [prefixMatrix,if_neg (show ¬ j ≤ i by exact not_le.mpr hij)]
  rw [prefixMap,LinearMap.det_prodMap, LinearMap.det_toLin', (prefixMatrix m).det_of_isLowerTriangular h]
  simp [prefixMatrix,two_mul,pow_add]

theorem prefix_preimage_volume {m : ℕ} (hm : 0 < m) (S : Set (Walk m)) :
    volume ((prefixMap m) ⁻¹' S) = (m:ℝ≥0∞)^(2*m) * volume S := by
  have h : LinearMap.det (prefixMap m) ≠ 0 := by rw [prefix_det]; positivity
  let : (volume : Measure (Walk m)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Fin m → ℝ)) (volume : Measure (Fin m → ℝ))
  rw [(volume : Measure (Walk m)).addHaar_preimage_linearMap h, prefix_det, ← inv_pow, inv_inv, abs_of_nonneg (by positivity),
    ENNReal.ofReal_pow (by positivity)]
  simp

def relabel {m : ℕ} (σ : Equiv.Perm (Fin m)) (w : Walk m) : Walk m :=
  (w.1 ∘ σ,w.2 ∘ σ)

theorem relabel_preserving {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    MeasurePreserving (relabel σ) volume volume := by
  have h := volume_measurePreserving_piCongrLeft (fun _ : Fin m => ℝ) σ.symm
  have he : (fun f : Fin m → ℝ => f ∘ σ) =
      MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) σ.symm := by
    funext f i
    simpa using (MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : Fin m => ℝ) σ.symm f (σ i)).symm
  change MeasurePreserving (Prod.map (fun f : Fin m → ℝ => f ∘ σ) (fun f : Fin m → ℝ => f ∘ σ))
    (volume.prod volume) (volume.prod volume)
  rw [he]
  exact h.prod h

def chamber {m : ℕ} (A : Set (Walk m)) := A ∩ {w | StrictMono w.1}

private theorem chamber_measurable {m : ℕ} {A : Set (Walk m)} (hA : MeasurableSet A) :
    MeasurableSet (chamber A) := by
  apply hA.inter
  have e : {w : Walk m | StrictMono w.1} =
      ⋂ (i : Fin m) (j : Fin m) (_ : i < j), {w : Walk m | w.1 i < w.1 j} := by
    ext w
    simp [StrictMono]
  rw [e]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt ((measurable_pi_apply i).comp measurable_fst)
      ((measurable_pi_apply j).comp measurable_fst)

/-- Relabeling the m points gives m! disjoint strict horizontal orders. -/
theorem chamber_bound {m : ℕ} (A : Set (Walk m)) (hA : MeasurableSet A)
    (hperm : ∀ σ w, relabel σ w ∈ A → w ∈ A) :
    (m.factorial : ℝ≥0∞)*volume (chamber A) ≤ volume A := by
  let E (σ : Equiv.Perm (Fin m)) := (relabel σ) ⁻¹' chamber A
  have hdis : Pairwise (fun σ τ => Disjoint (E σ) (E τ)) := by
    intro σ τ hστ
    apply Set.disjoint_left.mpr
    intro w hs ht
    have h₁ : StrictMono (w.1 ∘ σ) := hs.2
    have h₂ : StrictMono (w.1 ∘ τ) := ht.2
    have heq : w.1 ∘ σ = w.1 ∘ τ := by
      apply (h₁.range_inj h₂).mp
      rw [Set.range_comp,Set.range_comp,Equiv.range_eq_univ,Equiv.range_eq_univ]
    have hw : Function.Injective w.1 := fun a b hab => by
      have h := h₁.injective (a₁:=σ.symm a) (a₂:=σ.symm b) (by simpa using hab)
      simpa using congrArg σ h
    exact hστ (Equiv.ext fun i => hw (congrFun heq i))
  have hsub : (⋃ σ, E σ) ⊆ A := by
    intro w hw
    obtain ⟨σ,hσ⟩ := Set.mem_iUnion.mp hw
    exact hperm σ w hσ.1
  have hmeas := chamber_measurable hA
  have hmass (σ : Equiv.Perm (Fin m)) : volume (E σ) = volume (chamber A) :=
    (relabel_preserving σ).measure_preimage hmeas.nullMeasurableSet
  have H := measure_mono (μ:=volume) hsub
  rw [measure_iUnion hdis (fun σ => (relabel_preserving σ).measurable hmeas),tsum_fintype] at H
  simpa only [hmass,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,
    nsmul_eq_mul] using H

def prefixSum {m : ℕ} (u : Fin m → ℝ) (j : Fin m) := ∑ i ∈ Finset.Iic j, u i

theorem prefix_axis {m : ℕ} (u : Fin m → ℝ) (j : Fin m) :
    ((prefixMatrix m).toLin' u) j = (m:ℝ)⁻¹ * prefixSum u j := by
  rw [Matrix.toLin'_apply,Matrix.mulVec, dotProduct,prefixSum,Finset.mul_sum]
  have eq : Finset.Iic j = Finset.univ.filter (fun i : Fin m => i ≤ j) := by ext; simp
  rw [eq,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hij : i ≤ j <;> simp [prefixMatrix,hij]

theorem partial_strict {m : ℕ} {u : Fin m → ℝ} (hu : ∀ i, 0 < u i) :
    StrictMono (prefixSum u) := by
  intro i j hij
  apply Finset.sum_lt_sum_of_subset (Finset.Iic_subset_Iic.mpr hij.le)
    (Finset.mem_Iic.mpr (le_refl j)) (by simpa using hij.not_ge) (hu j)
  exact fun k _ _ => (hu k).le

theorem partial_range {m : ℕ} {u : Fin m → ℝ} (hu : ∀ i, u i ∈ Set.Icc 0 1)
    (j : Fin m) : (m:ℝ)⁻¹ * prefixSum u j ∈ Set.Icc 0 1 := by
  have H : prefixSum u j ≤ (m:ℝ) := calc
    _ ≤ ∑ i ∈ Finset.Iic j, (1:ℝ) := Finset.sum_le_sum fun i _ => (hu i).2
    _ ≤ ∑ _i : Fin m, (1:ℝ) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by simp)
    _ = _ := by simp
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
  constructor
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (hu i).1)
  · rw [← div_eq_inv_mul,div_le_one hp]
    exact H



def pathPoints {m : ℕ} (w : Walk m) : Fin (m+1) → ℝ×ℝ :=
  Fin.cases 0 (fun i => (prefixSum w.1 i, prefixSum w.2 i))

def walkEvent (m : ℕ) : Set (Walk m) :=
  box m ∩ {w | (∀ i, 0 < w.1 i) ∧ ConvexIndependent ℝ (pathPoints w)}

private theorem linear_image_independent {ι : Type*} {p : ι → ℝ×ℝ}
    (h : ConvexIndependent ℝ p) (L : (ℝ×ℝ) →ₗ[ℝ] ℝ×ℝ) (hi : Function.Injective L) :
    ConvexIndependent ℝ (L ∘ p) := by
  intro s i hmem
  apply h s i
  change L (p i) ∈ convexHull ℝ ((fun j => L (p j)) '' s) at hmem
  rw [← Set.image_image L p s,← L.image_convexHull] at hmem
  exact (hi.mem_set_image.mp hmem)

private theorem iid_perm {m : ℕ} (σ : Equiv.Perm (Fin m)) (w : Walk m)
    (h : relabel σ w ∈ iidEvent m) : w ∈ iidEvent m := by
  constructor
  · intro i
    simpa [relabel] using h.1 (σ.symm i)
  · change ConvexIndependent ℝ (point w)
    have H := h.2.comp_embedding σ.symm.toEmbedding
    convert! H using 1
    funext i
    simp [point, relabel]

theorem prefix_in_chamber {m : ℕ} (hm : 0 < m) {w : Walk m} (hw : w ∈ walkEvent m) :
    prefixMap m w ∈ chamber (iidEvent m) := by
  obtain ⟨hb,hx,hp⟩ := hw
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    change ((prefixMatrix m).toLin' w.1) i ∈ Set.Icc 0 1 ∧ ((prefixMatrix m).toLin' w.2) i ∈ Set.Icc 0 1
    rw [prefix_axis,prefix_axis]
    exact ⟨partial_range (fun j => (hb j).1) i,partial_range (fun j => (hb j).2) i⟩
  · change ConvexIndependent ℝ (point (prefixMap m w))
    let L := LinearMap.lsmul ℝ (ℝ×ℝ) (m:ℝ)⁻¹
    have hL : Function.Injective L := smul_right_injective _ (inv_ne_zero hm'.ne')
    have H := linear_image_independent (hp.comp_embedding (Fin.succEmb m)) L hL
    convert! H using 1
    funext j
    apply Prod.ext
    · exact prefix_axis w.1 j
    · exact prefix_axis w.2 j
  · intro i j hij
    change ((prefixMatrix m).toLin' w.1) i < ((prefixMatrix m).toLin' w.1) j
    rw [prefix_axis,prefix_axis]
    exact mul_lt_mul_of_pos_left (partial_strict hx hij) (inv_pos.mpr hm')

private theorem exposed_points {ι : Type*} [Fintype ι] (p : ι → ℝ×ℝ) :
    ConvexIndependent ℝ p ↔ ∀ t, ∃ f : StrongDual ℝ (ℝ×ℝ), ∀ s, s≠t → f (p s)<f (p t) := by
  constructor
  · intro h t
    let S : Set (ℝ×ℝ) := p '' ({t}ᶜ : Set ι)
    have hn : p t ∉ convexHull ℝ S := fun hh => (h _ _ hh) (Set.mem_singleton t)
    obtain ⟨f,u,hf,hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ S)
      (((Set.toFinite _).image p).isCompact_convexHull (𝕜:=ℝ)).isClosed hn
    exact ⟨f,fun s hs => (hf _ (subset_convexHull _ _ ⟨s,hs,rfl⟩)).trans hu⟩
  · intro h s t ht
    by_contra hts
    obtain ⟨f,hf⟩ := h t
    have hsub : p '' s ⊆ {y | f y < f (p t)} := by
      rintro _ ⟨v,hv,rfl⟩
      exact hf v (fun e => hts (e ▸ hv))
    have hc : Convex ℝ {y | f y < f (p t)} :=
      (convex_Iio _).linear_preimage f.toLinearMap
    exact lt_irrefl (f (p t)) (convexHull_min hsub hc ht)

private theorem independent_open {m k : ℕ} (p : Walk m → Fin k → ℝ×ℝ)
    (cont : ∀ j, Continuous (fun w => p w j)) :
    IsOpen {w : Walk m | ConvexIndependent ℝ (p w)} := by
  have e : {w : Walk m | ConvexIndependent ℝ (p w)} =
      ⋂ t : Fin k, ⋃ f : StrongDual ℝ (ℝ×ℝ),
        ⋂ s : {s : Fin k // s ≠ t}, {w | f (p w s.val)<f (p w t)} := by
    ext w
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,Set.mem_iUnion,exposed_points,Subtype.forall]
  rw [e]
  exact isOpen_iInter_of_finite fun t => isOpen_iUnion fun f => isOpen_iInter_of_finite fun s =>
    isOpen_lt (f.continuous.comp (cont s.val)) (f.continuous.comp (cont t))

private theorem box_measurable (m : ℕ) : MeasurableSet (box m) := by
  have e : box m = ⋂ i : Fin m, {w : Walk m | w.1 i ∈ Set.Icc 0 1} ∩
      {w : Walk m | w.2 i ∈ Set.Icc 0 1} := by ext w; simp [box]
  rw [e]
  exact MeasurableSet.iInter fun i => (measurableSet_Icc.preimage ((measurable_pi_apply i).comp measurable_fst)).inter
    (measurableSet_Icc.preimage ((measurable_pi_apply i).comp measurable_snd))

theorem iid_measurable (m : ℕ) : MeasurableSet (iidEvent m) :=
  (box_measurable m).inter (independent_open point (fun j =>
    ((continuous_apply j).comp continuous_fst).prodMk ((continuous_apply j).comp continuous_snd))).measurableSet

/-- Lebesgue volume of the actual prefix-sum event is bounded in terms of the
iid square event. The x-increment zero faces are omitted from the increment cube. -/
theorem compare_volume {m : ℕ} (hm : 0 < m) :
    (m.factorial:ℝ≥0∞) * volume (walkEvent m) ≤
      (m:ℝ≥0∞)^(2*m) * volume (iidEvent m) := by
  have hw : volume (walkEvent m) ≤ (m:ℝ≥0∞)^(2*m) * volume (chamber (iidEvent m)) := by
    rw [← prefix_preimage_volume hm]
    exact measure_mono (fun _ hw => prefix_in_chamber hm hw)
  calc
    _ ≤ _ := mul_le_mul_right hw _
    _ = (m:ℝ≥0∞)^(2*m) * ((m.factorial:ℝ≥0∞)*volume (chamber (iidEvent m))) := by ring
    _ ≤ _ := mul_le_mul_right (chamber_bound (iidEvent m) (iid_measurable _) iid_perm) _

/-- Permitting zero horizontal increments gives the same probability on the closed cube. -/
def closedEvent (m : ℕ) := box m ∩ {w | ConvexIndependent ℝ (pathPoints w)}

private theorem coordinate_ae_ne (m : ℕ) :
    ∀ᵐ w : Walk m ∂volume, ∀ i, w.1 i ≠ 0 := by
  apply ae_all_iff.mpr
  intro i
  have he := Measure.quasiMeasurePreserving_eval (fun _ : Fin m => (volume : Measure ℝ)) i
  have hp := (Measure.quasiMeasurePreserving_fst (μ:=(volume : Measure (Fin m → ℝ))) (ν:=(volume : Measure (Fin m → ℝ))))
  exact (he.comp hp).ae ((volume : Measure ℝ).ae_ne 0)

theorem closed_volume (m : ℕ) : volume (closedEvent m) = volume (walkEvent m) := by
  apply measure_congr
  filter_upwards [coordinate_ae_ne m] with w hw
  apply propext
  constructor
  · intro h
    exact ⟨h.1,fun i => lt_of_le_of_ne (h.1 i).1.1 (hw i).symm,h.2⟩
  · intro h
    exact ⟨h.1,h.2.2⟩

theorem box_volume (m : ℕ) : volume (box m) = 1 := by
  let B := Set.univ.pi (fun _ : Fin m => Set.Icc (0:ℝ) 1)
  have e : box m = B ×ˢ B := by
    ext w
    change (∀ i, w.1 i ∈ Set.Icc 0 1 ∧ w.2 i ∈ Set.Icc 0 1) ↔ _ ∈ _ ×ˢ _
    simp only [B,Set.mem_prod,Set.mem_univ_pi,forall_and]
  rw [e,Measure.volume_eq_prod,Measure.prod_prod]
  have hb : volume B = 1 := by unfold B; rw [volume_pi_pi]; simp
  simp [hb]

theorem upper_of_valtr {m : ℕ} (hm : 0 < m)
    (valtr : volume.real (iidEvent m) = ((((2*(m-1)).choose (m-1) : ℕ):ℝ)/m.factorial)^2) :
    volume.real (closedEvent m) ≤ valtrUpper m := by
  have hf : (volume : Measure (Walk m)) (iidEvent m) ≠ ⊤ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (measure_mono (Set.inter_subset_left)) (b:=volume (box m))
    simp [box_volume]
  have H := compare_volume hm
  rw [← closed_volume] at H
  have H' := ENNReal.toReal_mono (show (m:ℝ≥0∞)^(2*m)*volume (iidEvent m) ≠ ⊤ by finiteness) H
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast,ENNReal.toReal_pow,← Measure.real_def,
    valtr] at H'
  have hfac : 0 < (m.factorial:ℝ) := by positivity
  unfold valtrUpper
  rw [le_div_iff₀ (by positivity)]
  field_simp at H'
  nlinarith

def sigmaX {m : ℕ} (u : Fin m → ℝ) (t : Fin (m+1)) :=
  ∑ i : Fin m, if i.val < t.val then u i else 0

theorem path_eq {m : ℕ} (w : Walk m) (t : Fin (m+1)) :
    pathPoints w t = (sigmaX w.1 t,sigmaX w.2 t) := by
  cases t using Fin.cases with
  | zero => simp [pathPoints,sigmaX]; rfl
  | succ j =>
    have h (u : Fin m → ℝ) : prefixSum u j = sigmaX u j.succ := by
      have eq : Finset.Iic j = Finset.univ.filter (fun i : Fin m => i ≤ j) := by ext; simp
      simp only [prefixSum,sigmaX,eq,Finset.sum_filter,Fin.val_succ,Nat.lt_succ_iff,Fin.le_def]
    simp [pathPoints,h]

private theorem separator {m : ℕ} (hm : 0 < m) {f : Fin m → ℝ} (hf : StrictMono f)
    (t : Fin (m+1)) : ∃ c : ℝ, (∀ i : Fin m, i.val < t.val → f i < c) ∧
        (∀ i : Fin m, t.val ≤ i.val → c < f i) := by
  by_cases hz : t.val=0
  · refine ⟨f ⟨0,hm⟩-1, fun _ h => by omega,fun i _ => ?_⟩
    have h := hf.monotone (show (⟨0,hm⟩ : Fin m) ≤ i from Nat.zero_le _)
    linarith
  by_cases he : t.val=m
  · let last : Fin m := ⟨m-1,by omega⟩
    refine ⟨f last + 1,fun i _ => ?_,fun i h => by have := i.isLt; omega⟩
    have h := hf.monotone (show i ≤ last by change i.val ≤ m-1; have := i.isLt; omega)
    linarith
  let a : Fin m := ⟨t.val-1,by have := t.isLt; omega⟩
  let b : Fin m := ⟨t.val,by have := t.isLt; omega⟩
  obtain ⟨c,hac,hcb⟩ := exists_between (hf (show a < b by change t.val-1 < t.val; omega))
  exact ⟨c,fun i hi => (hf.monotone (show i ≤ a by change i.val ≤ t.val-1; omega)).trans_lt hac,
    fun i hi => hcb.trans_le (hf.monotone (show b ≤ i from hi))⟩

theorem increasing_slopes {m : ℕ} (hm : 0 < m) (w : Walk m)
    (hx : ∀ i, 0 < w.1 i) (hs : StrictMono (fun i => w.2 i / w.1 i)) :
    ConvexIndependent ℝ (pathPoints w) := by
  apply (exposed_points _).mpr
  intro t
  obtain ⟨c,hl,hr⟩ := separator hm hs t
  let f : StrongDual ℝ (ℝ×ℝ) := c • ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ
  let g (i : Fin m) := c*w.1 i - w.2 i
  have gl (i : Fin m) (hi : i.val < t.val) : 0 < g i := by
    have h := (div_lt_iff₀ (hx i)).mp (hl i hi)
    dsimp [g]; linarith
  have gr (i : Fin m) (hi : t.val ≤ i.val) : g i < 0 := by
    have h := (lt_div_iff₀ (hx i)).mp (hr i hi)
    dsimp [g]; linarith
  have eval (s : Fin (m+1)) : f (pathPoints w s) =
      ∑ i : Fin m, if i.val < s.val then g i else 0 := by
    rw [path_eq]
    change c * sigmaX w.1 s - sigmaX w.2 s = _
    rw [sigmaX,sigmaX,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i.val < s.val <;> simp [h,g]
  refine ⟨f,fun s hst => ?_⟩
  rw [eval,eval]
  by_cases hlt : s < t
  · let k : Fin m := ⟨s.val,by have := t.isLt; change s.val < t.val at hlt; omega⟩
    apply Finset.sum_lt_sum
    · intro i _
      split_ifs with ha hb hb
      · rfl
      · exact False.elim (hb (lt_trans ha hlt))
      · exact (gl i hb).le
      · rfl
    · exact ⟨k,Finset.mem_univ _,by simp [k,show s.val < t.val from hlt,gl k hlt]⟩
  · have hts : t < s := lt_of_le_of_ne (le_of_not_gt hlt) hst.symm
    let k : Fin m := ⟨t.val,by have := s.isLt; change t.val < s.val at hts; omega⟩
    apply Finset.sum_lt_sum
    · intro i _
      split_ifs with ha hb hb
      · rfl
      · exact (gr i (le_of_not_gt hb)).le
      · exact False.elim (ha (lt_trans hb hts))
      · rfl
    · exact ⟨k,Finset.mem_univ _,by simp [k,show t.val < s.val from hts,gr k (le_refl _)]⟩

theorem closed_measurable (m : ℕ) : MeasurableSet (closedEvent m) := by
  apply (box_measurable m).inter
  apply IsOpen.measurableSet
  apply independent_open
  intro j
  simp_rw [path_eq,sigmaX]
  apply Continuous.prodMk <;> apply continuous_finsetSum <;> intro i _ <;>
    by_cases h : i.val < j.val <;> simp only [h,if_true,if_false] <;> fun_prop

/-- Condition on the horizontal coordinates. A slope tie is a proper linear
hyperplane in the vertical coordinates whenever both denominators are nonzero. -/
private theorem slope_injective_ae (m : ℕ) :
    ∀ᵐ w : Walk m ∂volume, Function.Injective (fun i => w.2 i / w.1 i) := by
  have hp (i j : Fin m) (hij : i ≠ j) : ∀ᵐ w : Walk m ∂volume, w.2 i / w.1 i ≠ w.2 j / w.1 j := by
    change ∀ᵐ w ∂(volume.prod volume : Measure (Walk m)), _
    apply (Measure.ae_prod_iff_ae_ae (p:=fun w : Walk m => w.2 i / w.1 i ≠ w.2 j / w.1 j)
      ((measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl)).mpr
    have hx (k : Fin m) : ∀ᵐ x : Fin m → ℝ ∂volume, x k ≠ 0 :=
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin m => (volume : Measure ℝ)) k).ae (volume.ae_ne 0)
    filter_upwards [hx i,hx j] with x hi hj
    let L : (Fin m → ℝ) →ₗ[ℝ] ℝ := (x i)⁻¹ • LinearMap.proj i - (x j)⁻¹ • LinearMap.proj j
    have hker : LinearMap.ker L ≠ ⊤ := by
      intro heq
      have hmem : Pi.single i (1:ℝ) ∈ LinearMap.ker L := heq ▸ Submodule.mem_top
      change L _ = 0 at hmem
      simp [L,Pi.single_eq_of_ne hij.symm,hi] at hmem
    have hn := Measure.addHaar_submodule (volume : Measure (Fin m → ℝ)) (LinearMap.ker L) hker
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hn] with y hy
    intro h
    apply hy
    change L y = 0
    simpa [L,div_eq_inv_mul] using sub_eq_zero.mpr h
  have allp : ∀ᵐ w : Walk m ∂volume, ∀ (i j : Fin m), i≠j → w.2 i / w.1 i ≠ w.2 j / w.1 j := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    by_cases h : i=j
    · simp [h]
    · exact (hp i j h).mono fun _ hi _ => hi
  filter_upwards [allp] with w h
  exact fun i j he => by_contra fun hne => h i j hne he

private def sortedEvent (m : ℕ) : Set (Walk m) := box m ∩
  ({w | ∀ i, 0 < w.1 i} ∩ {w | StrictMono (fun i => w.2 i / w.1 i)})

private theorem sorted_measurable (m : ℕ) : MeasurableSet (sortedEvent m) := by
  apply (box_measurable m).inter
  apply MeasurableSet.inter
  · have e : {w : Walk m | ∀ i, 0 < w.1 i} = ⋂ i, {w : Walk m | 0 < w.1 i} := by ext; simp
    rw [e]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const ((measurable_pi_apply i).comp measurable_fst)
  · have e : {w : Walk m | StrictMono (fun i => w.2 i / w.1 i)} =
        ⋂ (i : Fin m) (j : Fin m) (_ : i < j), {w : Walk m | w.2 i / w.1 i < w.2 j / w.1 j} := by ext; simp [StrictMono]
    rw [e]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt (by fun_prop) (by fun_prop)

private theorem sorted_subset {m : ℕ} (hm : 0 < m) : sortedEvent m ⊆ closedEvent m := by
  intro w hw
  exact ⟨hw.1,increasing_slopes hm _ hw.2.1 hw.2.2⟩

private theorem one_order_mass (m : ℕ) :
    1 ≤ (m.factorial:ℝ≥0∞) * volume (sortedEvent m) := by
  let F (σ : Equiv.Perm (Fin m)) := relabel σ ⁻¹' sortedEvent m
  have hsub : box m ≤ᵐ[volume] ⋃ σ, F σ := by
    filter_upwards [slope_injective_ae m,coordinate_ae_ne m] with w hinj hx
    intro hw
    let σ := Tuple.sort (fun i => w.2 i / w.1 i)
    apply Set.mem_iUnion.mpr
    refine ⟨σ,?_⟩
    have hpos (i : Fin m) : 0 < (relabel σ w).1 i :=
      lt_of_le_of_ne (hw (σ i)).1.1 (hx (σ i)).symm
    have hsorted : StrictMono (fun i => (relabel σ w).2 i / (relabel σ w).1 i) :=
      (Tuple.monotone_sort _).strictMono_of_injective (hinj.comp σ.injective)
    exact ⟨fun i => hw (σ i), hpos, hsorted⟩
  have hbound := (measure_mono_ae hsub).trans (measure_iUnion_le (μ:=volume) F)
  have H (σ : Equiv.Perm (Fin m)) : volume (F σ) = volume (sortedEvent m) :=
    (relabel_preserving σ).measure_preimage (sorted_measurable m).nullMeasurableSet
  simpa only [box_volume,tsum_fintype,H,Finset.sum_const,Finset.card_univ,
    Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul] using hbound

theorem factorial_lower {m : ℕ} (hm : 0 < m) :
    1 ≤ (m.factorial:ℝ≥0∞) * volume (closedEvent m) :=
  (one_order_mass m).trans (mul_le_mul_right (measure_mono (sorted_subset hm)) _)

theorem two_orders_lower {m : ℕ} (hm : 2 ≤ m) :
    2 ≤ (m.factorial:ℝ≥0∞) * volume (closedEvent m) := by
  let A := sortedEvent m
  let B := Prod.swap ⁻¹' A
  have ha := sorted_measurable m
  have mp : MeasurePreserving (Prod.swap : Walk m → Walk m) volume volume := Measure.measurePreserving_swap
  have hb : MeasurableSet B := mp.measurable ha
  have hab : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro w hA hB
    let i : Fin m := ⟨0,by omega⟩
    let j : Fin m := ⟨1,by omega⟩
    have hij : i < j := by change 0 < 1; decide
    have h₁ := (div_lt_div_iff₀ (hA.2.1 i) (hA.2.1 j)).mp (hA.2.2 hij)
    have h₂ := (div_lt_div_iff₀ (hB.2.1 i) (hB.2.1 j)).mp (hB.2.2 hij)
    change w.1 i * w.2 j < w.1 j * w.2 i at h₂
    linarith
  have hsub : A ∪ B ⊆ closedEvent m := by
    apply Set.union_subset (sorted_subset (by omega))
    intro w hw
    have hs := sorted_subset (by omega : 0 < m) hw
    refine ⟨fun i => ⟨(hs.1 i).2,(hs.1 i).1⟩,?_⟩
    let T := LinearEquiv.prodComm ℝ ℝ ℝ
    have H := linear_image_independent hs.2 T.toLinearMap T.injective
    have he : pathPoints w = T ∘ pathPoints w.swap := by
      funext j
      simp only [Function.comp_apply,path_eq]
      rfl
    change ConvexIndependent ℝ (pathPoints w)
    rw [he]
    exact H
  have hvol := measure_mono (μ:=volume) hsub
  rw [measure_union hab hb,show volume B = volume A from mp.measure_preimage ha.nullMeasurableSet] at hvol
  have h := mul_le_mul_right hvol (m.factorial:ℝ≥0∞)
  rw [mul_add] at h
  exact (show (2:ℝ≥0∞) = 1+1 by norm_num).le.trans ((add_le_add (one_order_mass m) (one_order_mass m)).trans h)

theorem real_lower {m : ℕ} (hm : 0 < m) : 1 / (m.factorial:ℝ) ≤ volume.real (closedEvent m) := by
  have hfin : volume (closedEvent m) ≠ ⊤ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (measure_mono Set.inter_subset_left) (b:=volume (box m))
    simp [box_volume]
  have H := ENNReal.toReal_mono (show (m.factorial:ℝ≥0∞)*volume (closedEvent m) ≠ ⊤ by finiteness)
    (factorial_lower hm)
  rw [ENNReal.toReal_one,ENNReal.toReal_mul,ENNReal.toReal_natCast,← Measure.real_def] at H
  rw [div_le_iff₀ (show 0 < (m.factorial:ℝ) by positivity)]
  simpa only [mul_comm] using H

theorem rate_of_valtr (hvaltr : ∀ᶠ m : ℕ in atTop, volume.real (iidEvent m) =
      ((((2*(m-1)).choose (m-1) : ℕ):ℝ)/m.factorial)^2) :
    Tendsto (fun m : ℕ => Real.log (volume.real (closedEvent m)) / ((m:ℝ)*Real.log m))
      atTop (𝓝 (-1)) := by
  apply log_rate
  · filter_upwards [eventually_gt_atTop 0] with m hm using real_lower hm
  · filter_upwards [eventually_gt_atTop 0,hvaltr] with m hm hv using upper_of_valtr hm hv

end HullPlanarRate
end

namespace HullPlanarGlue
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

def split (x : HullCubes.Input m 2) : HullPlanarRate.Walk m :=
  (fun i => x (i,0),fun i => x (i,1))

private def index (m : ℕ) : Fin m ⊕ Fin m ≃ Fin m × Fin 2 where
  toFun := Sum.elim (fun i => (i,0)) (fun i => (i,1))
  invFun p := if p.2=0 then Sum.inl p.1 else Sum.inr p.1
  left_inv s := by cases s <;> simp
  right_inv p := by rcases p with ⟨i,j⟩; fin_cases j <;> simp

theorem split_preserving (m : ℕ) : MeasurePreserving (split (m:=m)) volume volume := by
  let e := index m
  have h₁ := volume_measurePreserving_piCongrLeft (fun _ : Fin m ⊕ Fin m => ℝ) e.symm
  have h₂ := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin m => ℝ)
  have E : split (m:=m) = MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin m => ℝ) ∘
      MeasurableEquiv.piCongrLeft (fun _ : Fin m ⊕ Fin m => ℝ) e.symm := by
    funext x
    apply Prod.ext <;> funext i
    · change x (i,0) = (MeasurableEquiv.piCongrLeft (fun _ : Fin m ⊕ Fin m => ℝ) e.symm) x (Sum.inl i)
      have H := MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : Fin m ⊕ Fin m => ℝ) e.symm x (e (Sum.inl i))
      simpa [e,index] using H.symm
    · change x (i,1) = (MeasurableEquiv.piCongrLeft (fun _ : Fin m ⊕ Fin m => ℝ) e.symm) x (Sum.inr i)
      have H := MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : Fin m ⊕ Fin m => ℝ) e.symm x (e (Sum.inr i))
      simpa [e,index] using H.symm
  rw [E]
  exact h₂.comp h₁

private theorem change_points {ι E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (L : E ≃ₗ[ℝ] F) (p : ι → E) :
    ConvexIndependent ℝ (L ∘ p) ↔ ConvexIndependent ℝ p := by
  have im (S : Set E) : convexHull ℝ (L '' S) = L '' convexHull ℝ S := L.toLinearMap.image_convexHull S |>.symm
  constructor
  · intro h s i hi
    apply h s i
    change L (p i) ∈ convexHull ℝ ((fun j => L (p j)) '' s)
    rw [← Set.image_image L p,im]
    exact Set.mem_image_of_mem _ hi
  · intro h s i hi
    apply h s i
    change L (p i) ∈ convexHull ℝ ((fun j => L (p j)) '' s) at hi
    rw [← Set.image_image L p,im] at hi
    exact L.injective.mem_set_image.mp hi

theorem good_iff (x : HullCubes.Input m 2) :
    HullCubes.Good x ↔ ConvexIndependent ℝ (HullPlanarRate.pathPoints (split x)) := by
  let e := LinearEquiv.finTwoArrow ℝ ℝ
  have H : HullPlanarRate.pathPoints (split x) = e ∘ HullCubes.positions x := by
    funext t
    rw [HullPlanarRate.path_eq]
    rfl
  rw [H]
  exact (change_points e _).symm

theorem probability_eq (m : ℕ) :
    HullCubes.probability m 2 = volume (HullPlanarRate.closedEvent m) := by
  rw [← (split_preserving m).measure_preimage (HullPlanarRate.closed_measurable _).nullMeasurableSet]
  apply measure_congr
  have ha : ∀ᵐ x : HullCubes.Input m 2 ∂volume, ∀ c, x c ≠ 1 := by
    apply ae_all_iff.mpr
    intro c
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin m × Fin 2 => (volume : Measure ℝ)) c).ae
      ((volume : Measure ℝ).ae_ne 1)
  filter_upwards [ha] with x hx
  apply propext
  change (x ∈ HullCubes.cube _ ∧ HullCubes.Good x) ↔
    (split x ∈ HullPlanarRate.box m ∧ ConvexIndependent ℝ (HullPlanarRate.pathPoints (split x)))
  rw [good_iff]
  apply and_congr_left
  intro _
  constructor
  · intro hb i
    exact ⟨⟨(hb (i,0) trivial).1,(hb (i,0) trivial).2.le⟩,
      ⟨(hb (i,1) trivial).1,(hb (i,1) trivial).2.le⟩⟩
  · intro hb c _
    rcases c with ⟨i,j⟩
    fin_cases j
    · exact ⟨(hb i).1.1,lt_of_le_of_ne (hb i).1.2 (hx _)⟩
    · exact ⟨(hb i).2.1,lt_of_le_of_ne (hb i).2.2 (hx _)⟩

theorem lower {m : ℕ} (hm : 0 < m) :
    1/(m.factorial:ℝ) ≤ (HullCubes.probability m 2).toReal := by
  rw [probability_eq]
  exact HullPlanarRate.real_lower hm

theorem two_slope_orders {m : ℕ} (hm : 2 ≤ m) :
    2/(m.factorial:ℝ) ≤ (HullCubes.probability m 2).toReal := by
  rw [probability_eq]
  have hfin : volume (HullPlanarRate.closedEvent m) ≠ ⊤ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (measure_mono Set.inter_subset_left) (b:=volume (HullPlanarRate.box m))
    simp [HullPlanarRate.box_volume]
  have H := ENNReal.toReal_mono (show (m.factorial:ℝ≥0∞)*volume (HullPlanarRate.closedEvent m) ≠ ⊤ by finiteness)
    (HullPlanarRate.two_orders_lower hm)
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast] at H
  rw [div_le_iff₀ (show 0 < (m.factorial:ℝ) by positivity)]
  simpa only [ENNReal.toReal_ofNat,mul_comm] using H

/-- The displayed iid-square hypothesis is Valtr's parallelogram theorem. -/
theorem upper {m : ℕ} (hm : 0 < m) (valtr : volume.real (HullPlanarRate.iidEvent m) =
    ((((2*(m-1)).choose (m-1) : ℕ):ℝ)/m.factorial)^2) :
    (HullCubes.probability m 2).toReal ≤ HullPlanarRate.valtrUpper m := by
  rw [probability_eq]
  exact HullPlanarRate.upper_of_valtr hm valtr

theorem rate (valtr : ∀ᶠ m : ℕ in atTop, volume.real (HullPlanarRate.iidEvent m) =
    ((((2*(m-1)).choose (m-1) : ℕ):ℝ)/m.factorial)^2) :
    Tendsto (fun m : ℕ => Real.log (HullCubes.probability m 2).toReal / ((m:ℝ)*Real.log m))
      atTop (𝓝 (-1)) := by
  simpa only [probability_eq,Measure.real_def] using HullPlanarRate.rate_of_valtr valtr
/-- The source counts m+1 points while the cubature uses m increments. -/
theorem rate_by_points (valtr : ∀ᶠ m : ℕ in atTop, volume.real (HullPlanarRate.iidEvent m) =
    ((((2*(m-1)).choose (m-1) : ℕ):ℝ)/m.factorial)^2) :
    Tendsto (fun m : ℕ => Real.log (HullCubes.probability m 2).toReal /
      (((m:ℝ)+1)*Real.log ((m:ℝ)+1))) atTop (𝓝 (-1)) := by
  have hh : Tendsto (fun m : ℕ => Real.log ((m:ℝ)+1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hd := Real.tendsto_log_nat_add_one_sub_log.div_atTop hh
  have hratio : Tendsto (fun m : ℕ => Real.log m / Real.log ((m:ℝ)+1)) atTop (𝓝 1) := by
    have H := (tendsto_const_nhds (x:=1)).sub hd
    rw [sub_zero] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hlog : 0 < Real.log ((m:ℝ)+1) := Real.log_pos (by have := Nat.cast_pos (α:=ℝ).mpr hm; linarith)
    field_simp
    ring
  have H := ((rate valtr).mul (tendsto_natCast_div_add_atTop (1:ℝ))).mul hratio
  simp only [mul_one] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hm' : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hlog := Real.log_pos hm'
  field_simp

end
end HullPlanarGlue

noncomputable section
namespace HullFiveGeometry
open Set Finset





def slope (a b : Plane) := (b.2-a.2)/(b.1-a.1)

private theorem support_iff {ι : Type*} [Fintype ι] (p : ι → Plane) :
    ConvexIndependent ℝ p ↔ ∀ t, ∃ f : StrongDual ℝ Plane, ∀ j, j≠t → f (p j)<f (p t) := by
  constructor
  · intro h t
    let S : Set Plane := p '' ({t}ᶜ : Set ι)
    have hn : p t ∉ convexHull ℝ S := fun hh => (h _ _ hh) (Set.mem_singleton t)
    obtain ⟨f,u,hf,hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ S)
      (((Set.toFinite _).image p).isCompact_convexHull (𝕜:=ℝ)).isClosed hn
    exact ⟨f,fun j hj => (hf _ (subset_convexHull _ _ ⟨j,hj,rfl⟩)).trans hu⟩
  · intro h s t ht
    by_contra hts
    obtain ⟨f,hf⟩ := h t
    have hsub : p '' s ⊆ {y | f y < f (p t)} := by
      rintro _ ⟨v,hv,rfl⟩
      exact hf v (fun e => hts (e ▸ hv))
    exact lt_irrefl (f (p t)) (convexHull_min hsub ((convex_Iio _).linear_preimage f.toLinearMap) ht)

/-- Strict separation of two finite sets of real slopes, including the two endpoints. -/
private theorem cut (A B : Finset ℝ) (h : ∀ a∈A, ∀ b∈B, a < b) :
    ∃ c, (∀ a∈A, a<c) ∧ (∀ b∈B, c<b) := by
  by_cases ha : A.Nonempty
  · by_cases hb : B.Nonempty
    · obtain ⟨c,h₁,h₂⟩ := exists_between (h _ (A.max'_mem ha) _ (B.min'_mem hb))
      exact ⟨c,fun a h => (A.le_max' _ h).trans_lt h₁,fun b h => h₂.trans_le (B.min'_le _ h)⟩
    · refine ⟨A.max' ha + 1,fun a h => ?_,fun _ h => (hb ⟨_,h⟩).elim⟩
      linarith [A.le_max' _ h]
  · by_cases hb : B.Nonempty
    · refine ⟨B.min' hb - 1,fun _ h => (ha ⟨_,h⟩).elim,fun b h => ?_⟩
      linarith [B.min'_le _ h]
    · exact ⟨0,fun _ h => (ha ⟨_,h⟩).elim,fun _ h => (hb ⟨_,h⟩).elim⟩

private theorem turn_eq (a b c : Plane) :
    turn a b c = (b.1-a.1)*(c.2-b.2) - (b.2-a.2)*(c.1-b.1) := rfl

private theorem compare {a b c : Plane} (ha : a.1 < b.1) (hb : b.1 < c.1) :
    (0 < turn a b c ↔ slope a b < slope b c) ∧
    (turn a b c < 0 ↔ slope b c < slope a b) := by
  rw [turn_eq,slope,slope,div_lt_div_iff₀ (sub_pos.mpr ha) (sub_pos.mpr hb),
    div_lt_div_iff₀ (sub_pos.mpr hb) (sub_pos.mpr ha)]
  constructor <;> constructor <;> intro h <;> nlinarith

private def score (a b : ℝ) : StrongDual ℝ Plane :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem score_eq (a b : ℝ) (p : Plane) : score a b p = a*p.1+b*p.2 := rfl

private theorem linear_eq (f : StrongDual ℝ Plane) (p : Plane) :
    f p = f (1,0)*p.1 + f (0,1)*p.2 := by
  have hp : p = p.1 • ((1,0):Plane) + p.2 • ((0,1):Plane) := by ext <;> simp
  calc
    _ = f (p.1 • ((1,0):Plane) + p.2 • ((0,1):Plane)) := congrArg f hp
    _ = _ := by simp only [map_add,map_smul,smul_eq_mul]; ring

private theorem slope_score {a b : Plane} (h : a.1 < b.1) (f : StrongDual ℝ Plane) :
    f b-f a = (b.1-a.1)*(f (1,0)+f (0,1)*slope a b) := by
  rw [linear_eq f a,linear_eq f b,slope]
  field_simp [ne_of_gt (sub_pos.mpr h)]
  ring

def SameTurns {N : ℕ} (p : Fin N → Plane) (t : Fin N) :=
  (∀ i k, i<t → t<k → 0 < turn (p i) (p t) (p k)) ∨
  (∀ i k, i<t → t<k → turn (p i) (p t) (p k) < 0)

theorem independent_iff {N : ℕ} (p : Fin N → Plane) (hx : StrictMono (fun i => (p i).1)) :
    ConvexIndependent ℝ p ↔ ∀ t, SameTurns p t := by
  rw [support_iff]
  apply forall_congr'
  intro t
  constructor
  · rintro ⟨f,hf⟩
    have H (i k : Fin N) (hi : i<t) (hk : t<k) :
        f (0,1)*slope (p t) (p k) < f (0,1)*slope (p i) (p t) := by
      have hl := sub_pos.mpr (hf i hi.ne)
      have hr := sub_neg.mpr (hf k hk.ne')
      rw [slope_score (hx hi) f] at hl
      rw [slope_score (hx hk) f] at hr
      linarith [pos_of_mul_pos_right hl (sub_pos.mpr (hx hi)).le,
        neg_of_mul_neg_right hr (sub_pos.mpr (hx hk)).le]
    by_cases hsign : f (0,1) < 0
    · left
      intro i k hi hk
      exact (compare (hx hi) (hx hk)).1.mpr (lt_of_not_ge fun hn => (H i k hi hk).not_ge (mul_le_mul_of_nonpos_left hn hsign.le))
    · right
      intro i k hi hk
      apply (compare (hx hi) (hx hk)).2.mpr
      exact lt_of_not_ge fun h => (H i k hi hk).not_ge (mul_le_mul_of_nonneg_left h (le_of_not_gt hsign))
  · intro h
    let A := (Finset.Iio t).image (fun i => slope (p i) (p t))
    let B := (Finset.Ioi t).image (fun k => slope (p t) (p k))
    have ha {i} (hi : i<t) : slope (p i) (p t) ∈ A := Finset.mem_image_of_mem _ (Finset.mem_Iio.mpr hi)
    have hb {k} (hk : t<k) : slope (p t) (p k) ∈ B := Finset.mem_image_of_mem _ (Finset.mem_Ioi.mpr hk)
    rcases h with h|h
    · have sep : ∀ a∈A,∀ b∈B,a<b := by
        intro a ha' b hb'
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha'
        obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hb'
        exact (compare (hx (Finset.mem_Iio.mp hi)) (hx (Finset.mem_Ioi.mp hk))).1.mp
          (h i k (Finset.mem_Iio.mp hi) (Finset.mem_Ioi.mp hk))
      obtain ⟨c,hl,hr⟩ := cut A B sep
      refine ⟨score c (-1),fun j hj => ?_⟩
      rw [score_eq,score_eq]
      rcases lt_or_gt_of_ne hj with hj|hj
      · have H := (div_lt_iff₀ (sub_pos.mpr (hx hj))).mp (hl _ (ha hj)); nlinarith
      · have H := (lt_div_iff₀ (sub_pos.mpr (hx hj))).mp (hr _ (hb hj)); nlinarith
    · have sep : ∀ b∈B,∀ a∈A,b<a := by
        intro b hb' a ha'
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha'
        obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hb'
        exact (compare (hx (Finset.mem_Iio.mp hi)) (hx (Finset.mem_Ioi.mp hk))).2.mp
          (h i k (Finset.mem_Iio.mp hi) (Finset.mem_Ioi.mp hk))
      obtain ⟨c,hr,hl⟩ := cut B A sep
      refine ⟨score (-c) 1,fun j hj => ?_⟩
      rw [score_eq,score_eq]
      rcases lt_or_gt_of_ne hj with hj|hj
      · have H := (lt_div_iff₀ (sub_pos.mpr (hx hj))).mp (hl _ (ha hj)); nlinarith
      · have H := (div_lt_iff₀ (sub_pos.mpr (hx hj))).mp (hr _ (hb hj)); nlinarith

end HullFiveGeometry
end

namespace HullFive
noncomputable section
open Finset HullFiveGeometry


abbrev Words := Fin 24
abbrev Times := Fin 10
abbrev Mask := Fin 8 → Bool
abbrev Coefs := Fin 6 → ℤ

def place : Words → Fin 4 → Fin 4 :=
  ![![0,1,2,3],![0,1,3,2],![0,2,1,3],![0,3,1,2],![0,2,3,1],![0,3,2,1],![1,0,2,3],![1,0,3,2],![2,0,1,3],![3,0,1,2],![2,0,3,1],![3,0,2,1],![1,2,0,3],![1,3,0,2],![2,1,0,3],![3,1,0,2],![2,3,0,1],![3,2,0,1],![1,2,3,0],![1,3,2,0],![2,1,3,0],![3,1,2,0],![2,3,1,0],![3,2,1,0]]
def first : Times → Fin 5 :=
  ![0,0,0,0,0,0,1,1,1,2]
def middle : Times → Fin 5 :=
  ![1,1,1,2,2,3,2,2,3,3]
def last : Times → Fin 5 :=
  ![2,3,4,3,4,4,3,4,4,4]
def forms : Fin 8 → Coefs :=
  ![![-1,-1,0,0,1,1],![-1,0,-1,1,0,-1],![-1,0,0,0,1,0],![-1,0,0,1,0,0],![-1,0,0,1,1,0],![0,-1,0,-1,0,1],![0,-1,0,0,0,1],![0,0,0,-1,0,1]]
def keys : Words → Times → Bool × Option (Fin 8) :=
  ![![(true,none),(true,none),(true,none),(true,none),(true,none),(true,none),(true,none),(true,none),(true,none),(true,none)],![(true,none),(true,none),(true,none),(true,none),(true,none),(false,some 5),(true,none),(true,none),(false,some 7),(false,none)],![(true,none),(true,none),(true,none),(false,some 3),(false,some 1),(true,none),(false,none),(true,some 7),(true,none),(true,none)],![(true,none),(true,none),(true,none),(true,none),(false,some 1),(false,some 4),(true,none),(true,some 7),(false,none),(false,none)],![(true,none),(true,none),(true,none),(false,some 2),(false,some 0),(false,some 5),(false,none),(false,none),(false,some 7),(true,none)],![(true,none),(true,none),(true,none),(false,some 6),(false,some 0),(false,some 4),(false,none),(false,none),(false,none),(false,none)],![(false,none),(true,some 3),(true,some 4),(true,none),(true,none),(true,none),(true,none),(true,none),(true,none),(true,none)],![(false,none),(true,some 2),(true,some 4),(true,none),(true,none),(false,some 5),(true,none),(true,none),(false,some 6),(false,none)],![(true,none),(true,some 3),(true,some 4),(false,none),(true,some 0),(true,none),(false,none),(true,some 6),(true,none),(true,none)],![(true,none),(true,none),(true,some 4),(true,none),(true,some 0),(false,none),(true,none),(true,some 6),(false,none),(false,none)],![(true,none),(true,some 2),(true,some 4),(false,none),(true,some 1),(false,some 5),(false,none),(false,none),(false,some 6),(true,none)],![(true,none),(true,none),(true,some 4),(false,some 7),(true,some 1),(false,none),(false,none),(false,none),(false,none),(false,none)],![(false,none),(false,none),(true,some 5),(false,some 3),(false,some 1),(true,none),(true,none),(true,none),(true,none),(true,none)],![(false,none),(true,some 6),(true,some 5),(true,none),(false,some 1),(false,some 4),(true,none),(true,none),(false,some 2),(false,none)],![(false,none),(false,none),(true,some 5),(false,none),(true,some 0),(true,none),(false,none),(true,some 2),(true,none),(true,none)],![(false,none),(true,some 7),(true,some 5),(true,none),(true,some 0),(false,none),(true,none),(true,some 2),(false,none),(false,none)],![(true,none),(true,some 6),(true,some 5),(false,none),(false,none),(false,some 4),(false,none),(false,none),(false,some 2),(true,none)],![(true,none),(true,some 7),(true,some 5),(false,none),(false,none),(false,none),(false,none),(false,none),(false,none),(false,none)],![(false,none),(false,none),(false,none),(false,some 2),(false,some 0),(false,some 5),(true,none),(true,none),(true,none),(true,none)],![(false,none),(false,none),(false,none),(false,some 6),(false,some 0),(false,some 4),(true,none),(true,none),(false,some 3),(false,none)],![(false,none),(false,none),(false,none),(false,none),(true,some 1),(false,some 5),(false,none),(true,some 3),(true,none),(true,none)],![(false,none),(false,none),(false,none),(false,some 7),(true,some 1),(false,none),(true,none),(true,some 3),(false,none),(false,none)],![(false,none),(false,none),(false,none),(false,none),(false,none),(false,some 4),(false,none),(false,none),(false,some 3),(true,none)],![(false,none),(false,none),(false,none),(false,none),(false,none),(false,none),(false,none),(false,none),(false,none),(false,none)]]


def low : Fin 6 → Fin 4 := ![0,0,0,1,1,2]
def high : Fin 6 → Fin 4 := ![1,2,3,2,3,3]

def minor (v : Fin 4 → Plane) (i : Fin 6) : ℝ := cross (v (low i)) (v (high i))
def value (D : Fin 6 → ℝ) (c : Coefs) : ℝ := ∑ i, (c i : ℝ)*D i

def pref (r : Words) (t : Fin 5) (a : Fin 4) : ℤ := if (place r a).val<t.val then 1 else 0
def lin (v : Fin 4 → Plane) (u : Fin 4 → ℤ) : Plane :=
  (∑ i, (u i : ℝ)*(v i).1, ∑ i, (u i : ℝ)*(v i).2)
def points (v : Fin 4 → Plane) (r : Words) (t : Fin 5) := lin v (pref r t)

def coefficient (x y z : Fin 4 → ℤ) (i : Fin 6) : ℤ :=
  (y (low i)-x (low i))*(z (high i)-y (high i)) -
    (y (high i)-x (high i))*(z (low i)-y (low i))

private theorem expand (v : Fin 4 → Plane) (x y z : Fin 4 → ℤ) :
    turn (lin v x) (lin v y) (lin v z) = value (minor v) (coefficient x y z) := by
  simp [turn,cross,lin,value,minor,coefficient,low,high,Fin.sum_univ_succ]
  ring

def coeff (r : Words) (t : Times) : Coefs := coefficient (pref r (first t))
  (pref r (middle t)) (pref r (last t))

theorem orient_value (v : Fin 4 → Plane) (r : Words) (t : Times) :
    turn (points v r (first t)) (points v r (middle t)) (points v r (last t)) =
      value (minor v) (coeff r t) := expand _ _ _ _

/-- Each code certifies the coefficient vector of the actual signed area. -/
def Valid (c : Coefs) (k : Bool × Option (Fin 8)) : Prop :=
  match k.2 with
  | none => if k.1 then (∀ i, 0 ≤ c i) ∧ ∃ i, 0 < c i else (∀ i, c i ≤ 0) ∧ ∃ i, c i < 0
  | some i => if k.1 then c= forms i else c= -forms i

instance (c : Coefs) (k : Bool × Option (Fin 8)) : Decidable (Valid c k) := by
  unfold Valid
  split <;> split <;> infer_instance

set_option maxRecDepth 12000 in
private theorem computed_codes : ∀ r : Words, ∀ t : Times, Valid (coeff r t) (keys r t) := by decide

def maskOf (D : Fin 6 → ℝ) : Mask := fun i => decide (0 < value D (forms i))
noncomputable def bit (s : Mask) (k : Bool × Option (Fin 8)) : Bool :=
  match k.2 with
  | none => k.1
  | some i => if k.1 then s i else !(s i)

private theorem value_neg (D : Fin 6 → ℝ) (c : Coefs) : value D (-c) = - value D c := by
  simp [value,← Finset.sum_neg_distrib]

private theorem code_correct {D : Fin 6 → ℝ} (hD : ∀ i, 0 < D i)
    (hg : ∀ i, value D (forms i) ≠ 0) {c : Coefs} {k : Bool × Option (Fin 8)} (hc : Valid c k) :
    (bit (maskOf D) k = true ↔ 0 < value D c) ∧
    (bit (maskOf D) k = false ↔ value D c < 0) := by
  rcases k with ⟨b,_|i⟩
  · cases b
    · obtain ⟨h,hj⟩ := hc
      obtain ⟨j,hj⟩ := hj
      have hv : value D c < 0 := Finset.sum_neg' (fun i _ => mul_nonpos_of_nonpos_of_nonneg
        (by exact_mod_cast h i) (hD i).le) ⟨j,mem_univ _,mul_neg_of_neg_of_pos (by exact_mod_cast hj) (hD j)⟩
      simp [bit,hv,hv.not_gt]
    · obtain ⟨h,hj⟩ := hc
      obtain ⟨j,hj⟩ := hj
      have hv : 0 < value D c := Finset.sum_pos' (fun i _ => mul_nonneg
        (by exact_mod_cast h i) (hD i).le) ⟨j,mem_univ _,mul_pos (by exact_mod_cast hj) (hD j)⟩
      simp [bit,hv,hv.not_gt]
  · cases b
    · change c = -forms i at hc
      rw [hc,value_neg]
      have hh := hg i
      rcases lt_or_gt_of_ne hh with hn|hp
      · simp [bit,maskOf,hn,hn.not_gt]
      · simp [bit,maskOf,hp,hp.not_gt]
    · change c = forms i at hc
      rw [hc]
      have hh := hg i
      rcases lt_or_gt_of_ne hh with hn|hp
      · simp [bit,maskOf,hn,hn.not_gt]
      · simp [bit,maskOf,hp,hp.not_gt]

def compatible (s : Mask) : Prop :=
  (s 5 → s 7) ∧ (s 1 → ¬s 7) ∧ (s 3 → s 4) ∧ (s 1 → s 3) ∧ (s 6 → s 0) ∧ (s 0 → s 2)
instance (s : Mask) : Decidable (compatible s) := by unfold compatible; infer_instance

private theorem relation (v : Fin 4 → Plane) :
    minor v 1 * minor v 4 = minor v 0 * minor v 5 + minor v 2 * minor v 3 := by
  simp [minor,low,high,cross]
  ring

theorem compatible_mask (v : Fin 4 → Plane) (h : ∀ i, 0 < minor v i) : compatible (maskOf (minor v)) := by
  let D := minor v
  have hforbid (he : D 4 ≤ D 0) (hf : D 1 ≤ D 5) : False := by
    have hprod := mul_le_mul he hf (h 1).le (h 0).le
    have hpl : D 1 * D 4 = D 0 * D 5 + D 2 * D 3 := relation v
    nlinarith [mul_pos (h 2) (h 3)]
  change compatible (maskOf D)
  simp [compatible,maskOf,value,forms,Fin.sum_univ_succ]
  have hA : 0 < D 0 := h _
  have hB : 0 < D 1 := h _
  have hC : 0 < D 2 := h _
  have hD : 0 < D 3 := h _
  have hE : 0 < D 4 := h _
  have hF : 0 < D 5 := h _
  refine ⟨by intro H; linarith,by intro H; linarith,by intro H; linarith,by intro H; linarith,?_,?_⟩
  · intro h₆
    by_contra! h₀
    exact hforbid (by linarith) (by linarith)
  · intro h₀
    by_contra! h₂
    exact hforbid (by linarith) (by linarith)

def passes (s : Mask) (r : Words) : Prop :=
  ∀ j : Fin 5, (∀ t, middle t = j → bit s (keys r t) = true) ∨
    (∀ t, middle t = j → bit s (keys r t) = false)

instance (s : Mask) (r : Words) : Decidable (passes s r) := by unfold passes; infer_instance

def countMask (s : Mask) := (univ.filter (passes s)).card

private theorem triples_complete : (∀ t, first t < middle t ∧ middle t < last t) ∧
    ∀ i j k : Fin 5, i < j → j < k → ∃ t, first t=i ∧ middle t=j ∧ last t=k := by decide

private theorem row_bijective : ∀ r : Words, Function.Bijective (place r) := by decide

theorem rows_exhaust : Function.Bijective (fun r : Words =>
    Equiv.ofBijective (place r) (row_bijective r)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro p q h
    have H : Function.Injective place := by decide
    exact H (congrArg (fun (s : Equiv.Perm (Fin 4)) => (s : Fin 4 → Fin 4)) h)
  · simp [Fintype.card_perm,Nat.factorial]

private theorem x_strict (v : Fin 4 → Plane) (hx : ∀ i, 0 < (v i).1) (r : Words) :
    StrictMono (fun t => (points v r t).1) := by
  intro i j hij
  obtain ⟨k,hk⟩ := (row_bijective r).surjective (⟨i.val,by have := j.isLt; change i.val < j.val at hij; omega⟩:Fin 4)
  change (∑ q, (pref r i q : ℝ)*(v q).1) < ∑ q,(pref r j q : ℝ)*(v q).1
  apply Finset.sum_lt_sum
  · intro q _
    by_cases hi : (place r q).val < i.val
    · simp [pref,hi,lt_trans hi hij]
    · by_cases hj : (place r q).val < j.val <;> simp [pref,hi,hj,(hx q).le]
  · exact ⟨k,mem_univ _,by simp [pref,hk,show i.val < j.val from hij,hx]⟩

theorem passes_iff (v : Fin 4 → Plane) (hx : ∀ i, 0 < (v i).1)
    (hD : ∀ i, 0 < minor v i) (hg : ∀ i, value (minor v) (forms i) ≠ 0) (r : Words) :
    passes (maskOf (minor v)) r ↔ ConvexIndependent ℝ (points v r) := by
  rw [independent_iff _ (x_strict v hx r)]
  have h t := code_correct hD hg (computed_codes r t)
  unfold passes SameTurns
  apply forall_congr'
  intro j
  apply or_congr
  · constructor
    · intro H i k hij hjk
      obtain ⟨t,rfl,rfl,rfl⟩ := triples_complete.2 i j k hij hjk
      rw [orient_value]; exact (h t).1.mp (H _ rfl)
    · intro H t hmid
      rw [← hmid] at H
      apply (h t).1.mpr
      rw [← orient_value]
      exact H _ _ (triples_complete.1 t).1 (triples_complete.1 t).2
  · constructor
    · intro H i k hij hjk
      obtain ⟨t,rfl,rfl,rfl⟩ := triples_complete.2 i j k hij hjk
      rw [orient_value]; exact (h t).2.mp (H _ rfl)
    · intro H t hmid
      rw [← hmid] at H
      apply (h t).2.mpr
      rw [← orient_value]
      exact H _ _ (triples_complete.1 t).1 (triples_complete.1 t).2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2400000 in
private theorem table : ∀ s : Mask, compatible s → countMask s = 6 ∨ countMask s = 8 := by decide

/-- Ordered samples are indexed by the 24 distinct bijections in rows_exhaust. -/
def goodOrders (v : Fin 4 → Plane) : Finset Words := by
  classical
  exact univ.filter (fun r => ConvexIndependent ℝ (points v r))

theorem dichotomy (v : Fin 4 → Plane) (hx : ∀ i, 0 < (v i).1)
    (hD : ∀ i, 0 < minor v i) (hg : ∀ i, value (minor v) (forms i) ≠ 0) :
    (goodOrders v).card = 6 ∨ (goodOrders v).card = 8 := by
  have heq : goodOrders v = univ.filter (passes (maskOf (minor v))) := by
    classical
    ext r
    simp only [goodOrders,mem_filter,mem_univ,true_and,passes_iff v hx hD hg r]
  rw [heq]
  exact table _ (compatible_mask v hD)

private theorem each_form : ∀ i : Fin 8, ∃ r : Words, ∃ t : Times,
    ∃ b : Bool, keys r t = (b,some i) := by decide

/-- No geometric assumption other than strict positive horizontal components, sorted
slopes, and the absence of collinear triples in all permutations. -/
theorem geometric_dichotomy (v : Fin 4 → Plane) (hx : ∀ i, 0 < (v i).1)
    (hs : StrictMono (fun i => (v i).2 / (v i).1))
    (hg : ∀ (r : Words) (i j k : Fin 5), i < j → j < k →
      turn (points v r i) (points v r j) (points v r k) ≠ 0) :
    (goodOrders v).card = 6 ∨ (goodOrders v).card = 8 := by
  apply dichotomy v hx
  · intro i
    have h : ∀ i : Fin 6, low i < high i := by decide
    have hi := (div_lt_div_iff₀ (hx _) (hx _)).mp (hs (h i))
    unfold minor cross
    linarith
  · intro i
    obtain ⟨r,t,b,hk⟩ := each_form i
    have hv := computed_codes r t
    rw [hk] at hv
    have hn := hg r _ _ _ (triples_complete.1 t).1 (triples_complete.1 t).2
    rw [orient_value] at hn
    cases b
    · change coeff r t = -forms i at hv
      rw [hv,value_neg] at hn
      simpa using hn
    · change coeff r t = forms i at hv
      rwa [hv] at hn

/-- Genuine permutation of the four increments, with its five prefix sums. -/




private def rowPerm (r : Words) : Equiv.Perm (Fin 4) := Equiv.ofBijective (place r) (row_bijective r)

private theorem eq_path (v : Fin 4 → Plane) (r : Words) :
    points v r = prefixPath v (rowPerm r).symm := by
  funext t
  ext
  · simp only [points,lin,prefixPath,Prod.fst_sum]
    apply Fintype.sum_equiv (rowPerm r)
    intro a
    simp only [Equiv.symm_apply_apply]
    change (pref r t a : ℝ) * (v a).1 = (if (place r a).val < t.val then v a else 0).1
    split <;> rename_i h <;> simp [pref,h]
  · simp only [points,lin,prefixPath,Prod.snd_sum]
    apply Fintype.sum_equiv (rowPerm r)
    intro a
    simp only [Equiv.symm_apply_apply]
    change (pref r t a : ℝ) * (v a).2 = (if (place r a).val < t.val then v a else 0).2
    split <;> rename_i h <;> simp [pref,h]

private theorem count_perm (v : Fin 4 → Plane) : (goodOrders v).card = (successful v).card := by
  classical
  apply Finset.card_bijective (fun r => (rowPerm r).symm) (Equiv.symm_bijective.comp rows_exhaust)
  intro r
  simp [goodOrders,successful,eq_path]

private theorem count_relabel (v : Fin 4 → Plane) (ρ : Equiv.Perm (Fin 4)) :
    (successful (v ∘ ρ)).card = (successful v).card := by
  classical
  apply Finset.card_bijective (fun σ : Equiv.Perm (Fin 4) => σ.trans ρ)
  · exact ⟨fun σ τ h => Equiv.ext (fun i => ρ.injective (Equiv.congr_fun h i)),
      fun σ => ⟨σ.trans ρ.symm,Equiv.ext (fun i => ρ.apply_symm_apply _)⟩⟩
  · intro r
    simp only [successful,mem_filter,mem_univ,true_and]
    rfl

private theorem starts : ∀ i j : Fin 4, i≠j → ∃ r : Words, place r i=0 ∧ place r j=1 := by decide

/-- Four increments with positive horizontal coordinates, with no collinear triple
in any of the 24 reorderings. No order on the input labels is required. -/
theorem permutation_dichotomy (v : Fin 4 → Plane) (hx : ∀ i, 0 < (v i).1)
    (hg : ∀ (σ : Equiv.Perm (Fin 4)) (i j k : Fin 5), i < j → j < k →
      turn (prefixPath v σ i) (prefixPath v σ j) (prefixPath v σ k) ≠ 0) :
    (successful v).card = 6 ∨ (successful v).card = 8 := by
  let slope := fun i => (v i).2 / (v i).1
  have hi : Function.Injective slope := by
    intro i j h
    by_contra hne
    obtain ⟨r,h₀,h₁⟩ := starts i j hne
    let σ := (rowPerm r).symm
    have ei : σ 0 = i := (Equiv.symm_apply_eq _).mpr h₀.symm
    have ej : σ 1 = j := (Equiv.symm_apply_eq _).mpr h₁.symm
    have hn := hg σ 0 1 2 (by decide) (by decide)
    have hh := (div_eq_div_iff (hx i).ne' (hx j).ne').mp h
    norm_num [prefixPath,Fin.sum_univ_succ,turn,cross,ei,ej] at hn
    exact hn (by linarith)
  let ρ := Tuple.sort slope
  have hs : StrictMono (slope ∘ ρ) := (Tuple.monotone_sort slope).strictMono_of_injective
    (hi.comp ρ.injective)
  have hsorted := geometric_dichotomy (v ∘ ρ) (fun i => hx _) hs (by
    intro r i j k hij hjk
    rw [eq_path]
    exact hg (((rowPerm r).symm).trans ρ) i j k hij hjk)
  rwa [count_perm,count_relabel] at hsorted

end
end HullFive

end OMA.S_mo_366424

open OMA.S_mo_366424
theorem OMA.solution : type_of% @OMA.S_mo_366424.main := by
  simp only [HullOriginal.probability_eq]
  refine ⟨HullCubes.probability_count, fun _ _ _ => HullGridBound.count_error_all,
    fun _ _ => HullGridBound.count_tendsto,
    ?_, fun _ => HullPlanarGlue.two_slope_orders, fun _ => HullPlanarGlue.upper,
    HullFive.permutation_dichotomy, HullPlanarGlue.rate_by_points⟩
  intro m d hm
  cases m with
  | succ m => exact HullGridBound.high_probability_one (Nat.zero_lt_succ _) hm
  | zero =>
    rw [← HullOriginal.probability_eq, HullOriginal.probability]
    let _ : Subsingleton (Fin (0+1)) := ⟨fun i j => Fin.ext (by omega)⟩
    have h : {x : HullCubes.Input (0+1) d | ConvexIndependent ℝ (HullOriginal.arrive x)} = Set.univ :=
      Set.eq_univ_of_forall fun _ => Subsingleton.convexIndependent _
    rw [h,HullOriginal.iid, MeasureTheory.measure_univ]
