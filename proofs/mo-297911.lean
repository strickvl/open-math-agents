import OMAStatements.S_mo_297911
namespace OMA.S_mo_297911

namespace CubeUpper
open Finset












noncomputable def length {d m : ℕ} (p : Fin (m+1) → Vertex d) : ℝ :=
  ∑ i, Real.sqrt (dim (edgeFaces p i))

theorem free_face {d : ℕ} (v w : Vertex d) :
    free (face v w) = univ.filter (fun i => v i ≠ w i) := by
  ext i
  by_cases h : v i = w i <;> simp [free,face,h]

private def fiber {d : ℕ} (S : Finset (Fin d)) :
    {f : Face d // free f = S} ≃ ({i : Fin d // i ∉ S} → Bool) where
  toFun f := fun i => (f.val i.val).getD false
  invFun g := ⟨fun i => if h : i ∈ S then none else some (g ⟨i,h⟩),by
    ext i
    by_cases h : i ∈ S <;> simp [free,h]⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    have hm : i ∈ S ↔ f.val i = none := by
      have ht : i ∈ free f.val ↔ f.val i = none := by simp [free]
      simpa only [f.property] using ht
    by_cases h : i ∈ S
    · simp [h,hm.mp h]
    · have hn := fun he => h (hm.mpr he)
      cases he : f.val i with
      | none => exact False.elim (hn he)
      | some v => simp [h,he]
  right_inv g := by funext i; simp [i.property]

theorem card_fixed {d : ℕ} (S : Finset (Fin d)) :
    (univ.filter (fun f : Face d => free f = S)).card = 2^(d-S.card) := by
  classical
  have H := Fintype.card_congr (fiber S)
  rw [Fintype.card_fun,Fintype.card_subtype_compl (fun i : Fin d => i ∈ S)] at H
  simpa [Fintype.subtype_card] using H

theorem card_dim (d k : ℕ) :
    (univ.filter (fun f : Face d => dim f = k)).card = d.choose k * 2^(d-k) := by
  classical
  have H := sum_card_fiberwise_eq_card_filter (univ : Finset (Face d))
    ((univ : Finset (Fin d)).powersetCard k) free
  simp only [mem_powersetCard_univ] at H
  unfold dim
  rw [←H]
  calc
    _ = ∑ _S ∈ (univ : Finset (Fin d)).powersetCard k, 2^(d-k) := by
      refine sum_congr rfl fun S hS => ?_
      rw [card_fixed,mem_powersetCard_univ.mp hS]
    _ = _ := by simp [card_powersetCard]

theorem card_edges_dim {m d : ℕ} (e : Fin m → Face d) (he : Function.Injective e) (k : ℕ) :
    (univ.filter (fun i => dim (e i) = k)).card ≤ d.choose k * 2^(d-k) := by
  classical
  rw [← card_dim, ←card_image_of_injective _ he]
  apply card_le_card
  intro f hf
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hf
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩



private theorem extra_nonneg (t k : ℕ) : 0 ≤ extra t k := by
  by_cases h : t < k
  · rw [extra,if_pos h]
    exact sub_nonneg.mpr (Real.sqrt_le_sqrt (by exact_mod_cast h.le))
  · simp [extra,h]

private theorem len_le_extra (t k : ℕ) : Real.sqrt k ≤ Real.sqrt t + extra t k := by
  by_cases h : t<k
  · simp [extra,h]
  · simpa [extra,h] using Real.sqrt_le_sqrt (by exact_mod_cast le_of_not_gt h : (k:ℝ) ≤ t)



theorem length_le_budget {m d : ℕ} (p : Fin (m+1) → Vertex d)
    (hp : Function.Injective p) (he : Function.Injective (edgeFaces p)) (t : ℕ) :
    length p ≤ budget d t := by
  classical
  let e := edgeFaces p
  have hcard := Fintype.card_le_of_injective _ hp
  have hc : m+1 ≤ 2^d := by simpa [Vertex,Fintype.card_pi] using hcard
  have hmr : (m:ℝ) ≤ (2^d-1:ℕ) := by exact_mod_cast (show m ≤ 2^d-1 by omega)
  have hf (i : Fin m) (_ : i ∈ (univ : Finset (Fin m))) : dim (e i) ∈ range (d+1) := by
    apply mem_range.mpr
    have hh := (free (e i)).card_le_univ
    simpa [dim] using Nat.lt_succ_of_le hh
  have H := sum_fiberwise_of_maps_to' hf (extra t)
  have hb : (∑ i, extra t (dim (e i))) ≤
      ∑ k ∈ range (d+1), ((d.choose k*2^(d-k):ℕ):ℝ)*extra t k := by
    rw [←H]
    refine sum_le_sum (fun k _ => ?_)
    simp only [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_edges_dim e he k) (extra_nonneg t k)
  calc
    length p ≤ ∑ i, (Real.sqrt t + extra t (dim (e i))) :=
      sum_le_sum (fun i _ => len_le_extra t (dim (e i)))
    _ = (m:ℝ)*Real.sqrt t + ∑ i, extra t (dim (e i)) := by simp [sum_add_distrib]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hmr (Real.sqrt_nonneg _)) hb

theorem upper_five {m : ℕ} (p : Fin (m+1) → Vertex 5)
    (hp : Function.Injective p) (he : Function.Injective (edgeFaces p)) :
    length p ≤ Real.sqrt 5 + 20 + 20*Real.sqrt 3 := by
  have H := length_le_budget p hp he 3
  norm_num [budget,extra,sum_range_succ,Nat.choose] at H
  linarith

theorem upper_six {m : ℕ} (p : Fin (m+1) → Vertex 6)
    (hp : Function.Injective p) (he : Function.Injective (edgeFaces p)) :
    length p ≤ Real.sqrt 6 + 12*Real.sqrt 5 + 100 := by
  have H := length_le_budget p hp he 4
  norm_num [budget,extra,sum_range_succ,Nat.choose] at H
  linarith

theorem upper_seven {m : ℕ} (p : Fin (m+1) → Vertex 7)
    (hp : Function.Injective p) (he : Function.Injective (edgeFaces p)) :
    length p ≤ Real.sqrt 7 + 14*Real.sqrt 6 + 84*Real.sqrt 5 + 56 := by
  have H := length_le_budget p hp he 4
  norm_num [budget,extra,sum_range_succ,Nat.choose] at H
  linarith

theorem upper_eight {m : ℕ} (p : Fin (m+1) → Vertex 8)
    (hp : Function.Injective p) (he : Function.Injective (edgeFaces p)) :
    length p ≤ Real.sqrt 8 + 16*Real.sqrt 7 + 112*Real.sqrt 6 + 126*Real.sqrt 5 := by
  have H := length_le_budget p hp he 5
  norm_num [budget,extra,sum_range_succ,Nat.choose] at H
  linarith

end CubeUpper

namespace CubeGeometry
open CubeUpper Finset
noncomputable section

variable {d m : ℕ}



theorem point_apply (v : Vertex d) (i : Fin d) :
    point v i = if v i then 1 else 0 := rfl

theorem point_injective : Function.Injective (@point d) := by
  intro v w h
  funext i
  have hi := congrArg (fun z : EuclideanSpace ℝ (Fin d) => z i) h
  change point v i = point w i at hi
  cases hv : v i <;> cases hw : w i <;> first | rfl | norm_num [point_apply,hv,hw] at hi

private def decode (x : ℝ) : Option Bool :=
  if x = 0 then some false else if x = 1 then some true else none

private theorem decode_point (v : Vertex d) (i : Fin d) :
    decode (point v i) = some (v i) := by
  cases h : v i <;> norm_num [point_apply,decode,h]

private theorem decode_open {v w : Vertex d} {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ openSegment ℝ (point v) (point w)) (i : Fin d) :
    decode (z i) = face v w i := by
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hz
  cases hv : v i <;> cases hw : w i <;>
    simp [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,point_apply,face,hv,hw,
      decode,hab,ne_of_gt ha,ne_of_gt hb,show a ≠ 1 by linarith,show b ≠ 1 by linarith]

def center (f : Face d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => match f i with
    | some false => 0
    | some true => 1
    | none => 1/2)

theorem center_mem_open (v w : Vertex d) :
    center (face v w) ∈ openSegment ℝ (point v) (point w) := by
  refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
  ext i
  change 1/2 * point v i + 1/2 * point w i = _
  cases hv : v i <;> cases hw : w i <;>
    norm_num [center,face,hv,hw,point_apply]

theorem open_intersection_iff (v w u s : Vertex d) :
    (openSegment ℝ (point v) (point w) ∩ openSegment ℝ (point u) (point s)).Nonempty ↔
      face v w = face u s := by
  constructor
  · rintro ⟨z,hz,ht⟩
    exact funext fun i => (decode_open hz i).symm.trans (decode_open ht i)
  · intro h
    exact ⟨center (face v w),center_mem_open v w,h ▸ center_mem_open u s⟩

theorem vertex_not_in_open {v w : Vertex d} (h : v ≠ w) (u : Vertex d) :
    point u ∉ openSegment ℝ (point v) (point w) := by
  intro hz
  apply h
  funext i
  by_contra hi
  have hg := decode_open hz i
  rw [decode_point] at hg
  simp [face,hi] at hg



private theorem coincident_endpoint {v w u s : Vertex d}
    (hvw : v ≠ w) (hf : face v w ≠ face u s) {z : EuclideanSpace ℝ (Fin d)}
    (h1 : z ∈ segment ℝ (point v) (point w)) (h2 : z ∈ segment ℝ (point u) (point s)) :
    z = point v ∨ z = point w := by
  by_contra! hn
  have ho := mem_openSegment_of_ne_left_right hn.1.symm hn.2.symm h1
  rw [← insert_endpoints_openSegment] at h2
  rcases h2 with he | he | ht
  · exact vertex_not_in_open hvw u (he ▸ ho)
  · exact vertex_not_in_open hvw s (he ▸ ho)
  · exact hf ((open_intersection_iff v w u s).mp ⟨z,ho,ht⟩)

theorem simple_iff (p : Fin (m+1) → Vertex d) (hp : Function.Injective p) :
    Simple p ↔ Function.Injective (edgeFaces p) := by
  have hne (i : Fin m) : p i.castSucc ≠ p i.succ := by
    intro he
    have hi := congrArg Fin.val (hp he)
    simp at hi
  constructor
  · intro hs i j hij
    by_contra h
    obtain ⟨z,hzi,hzj⟩ :=
      (open_intersection_iff (p i.castSucc) (p i.succ) (p j.castSucc) (p j.succ)).mpr hij
    obtain ⟨k,_,_,rfl⟩ := hs i j h z (openSegment_subset_segment _ _ _ hzi)
      (openSegment_subset_segment _ _ _ hzj)
    exact vertex_not_in_open (hne i) (p k) hzi
  · intro hf i j hij z hzi hzj
    have hn : edgeFaces p i ≠ edgeFaces p j := fun he => hij (hf he)
    have hi := coincident_endpoint (hne i) hn hzi hzj
    have hj := coincident_endpoint (hne j) (Ne.symm hn) hzj hzi
    have endpoint (k : Fin (m+1)) (hk : k = i.castSucc ∨ k = i.succ) (hz : z = point (p k)) :
        ∃ k : Fin (m+1), (k = i.castSucc ∨ k = i.succ) ∧
          (k = j.castSucc ∨ k = j.succ) ∧ z = point (p k) := by
      refine ⟨k,hk,?_,hz⟩
      exact hj.imp (fun he => hp (point_injective (hz.symm.trans he)))
        (fun he => hp (point_injective (hz.symm.trans he)))
    exact hi.elim (endpoint _ (Or.inl rfl)) (endpoint _ (Or.inr rfl))

theorem dist_eq (v w : Vertex d) :
    dist (point v) (point w) = Real.sqrt (dim (face v w)) := by
  rw [EuclideanSpace.dist_eq,dim,free_face]
  congr 1
  have h (i : Fin d) : dist (point v i) (point w i)^2 =
      if v i ≠ w i then (1:ℝ) else 0 := by
    cases hv : v i <;> cases hw : w i <;> norm_num [Real.dist_eq,point_apply,hv,hw]
  simp_rw [h]
  rw [Finset.sum_boole]

theorem length_eq (p : Fin (m+1) → Vertex d) :
    (∑ i : Fin m, dist (point (p i.castSucc)) (point (p i.succ))) = CubeUpper.length p := by
  simp [CubeUpper.length,edgeFaces,dist_eq]

end
end CubeGeometry

namespace CubeDP

variable {V F : Type*} [DecidableEq V] [DecidableEq F]



def feasible (face : V → V → F) : ℕ → V → Finset V → Finset F → List V → Prop
  | 0, _, _, _, [] => True
  | n+1, x, U, S, y::p => y∈U ∧ face x y ∉ S ∧ feasible face n y (U.erase y) (insert (face x y) S) p
  | _, _, _, _, _ => False



theorem correct (face : V → V → F) (dist : V → V → ℝ)
    (n : ℕ) (x : V) (U : Finset V) (S : Finset F) :
    (∀ w, best face dist n x U S = some w → feasible face n x U S w) ∧
    (∀ p, feasible face n x U S p → ∃ w,
      best face dist n x U S = some w ∧ weight dist x p ≤ weight dist x w) := by
  induction n generalizing x U S with
  | zero =>
    constructor
    · intro w h
      have he : ([] : List V) = w := Option.some.inj h
      subst w
      trivial
    · intro p hp
      cases p with
      | nil => exact ⟨[],rfl,le_rfl⟩
      | cons y p => exact False.elim hp
  | succ n ih =>
    let cand := fun y => if face x y ∈ S then none else
      (best face dist n y (U.erase y) (insert (face x y) S)).map (y :: ·)
    let L := U.toList.filterMap cand
    have good (w : List V) (hw : w ∈ L) : feasible face (n+1) x U S w := by
      obtain ⟨y,hy,hm⟩ := List.mem_filterMap.mp hw
      have hyU : y∈U := Finset.mem_toList.mp hy
      by_cases he : face x y ∈ S
      · simp [cand,he] at hm
      · obtain ⟨q,hq,rfl⟩ : ∃ q, best face dist n y (U.erase y) (insert (face x y) S)=some q ∧ y::q=w := by
          simpa [cand,he,Option.map_eq_some_iff] using hm
        exact ⟨hyU,he,(ih y _ _).1 q hq⟩
    constructor
    · intro w h
      exact good w (List.argmax_mem (f:=weight dist x) (show w ∈ L.argmax (weight dist x) from h))
    · intro p hp
      cases p with
      | nil => exact False.elim hp
      | cons y q =>
        obtain ⟨hy,he,hr⟩ := hp
        obtain ⟨v,hv,hle⟩ := (ih y _ _).2 q hr
        have hc : y::v ∈ L := List.mem_filterMap.mpr
          ⟨y,Finset.mem_toList.mpr hy,by simp [cand,he,hv]⟩
        cases hh : L.argmax (weight dist x) with
        | none =>
          have hnil := List.argmax_eq_none.mp hh
          simp [hnil] at hc
        | some w =>
          have hw : w ∈ L.argmax (weight dist x) := hh
          exact ⟨w,hh,(add_le_add_right hle _).trans (List.le_of_mem_argmax hc hw)⟩

end CubeDP

namespace CubeDP
variable {V F : Type*} [DecidableEq V] [DecidableEq F]



theorem feasible_iff (face : V → V → F) (n : ℕ) (x : V)
    (U : Finset V) (S : Finset F) (p : List V) :
    feasible face n x U S p ↔ p.length=n ∧ p.Nodup ∧ (∀ z ∈ p, z∈U) ∧
      (faces face x p).Nodup ∧ ∀ f ∈ faces face x p, f∉S := by
  induction n generalizing x U S p with
  | zero =>
    cases p <;> simp [feasible,faces]
  | succ n ih =>
    cases p with
    | nil => simp [feasible]
    | cons y p =>
      simp only [feasible,faces,ih,List.length_cons,Nat.add_left_inj,
        List.nodup_cons,List.forall_mem_cons,Finset.mem_erase,Finset.mem_insert,not_or]
      constructor
      · rintro ⟨hy,hs,hn,hp,ht,hf,hg⟩
        exact ⟨hn,⟨fun hm => (ht _ hm).1 rfl,hp⟩,⟨hy,fun z hz => (ht z hz).2⟩,
          ⟨fun hm => (hg _ hm).1 rfl,hf⟩,hs,fun f hh => (hg f hh).2⟩
      · rintro ⟨hn,⟨hy,hp⟩,⟨hU,hpU⟩,⟨hf,hfs⟩,hS,hfS⟩
        exact ⟨hU,hS,hn,hp,fun z hz => ⟨fun he => hy (he ▸ hz),hpU z hz⟩,
          hfs,fun f hh => ⟨fun he => hf (he ▸ hh),hfS f hh⟩⟩

theorem initial_feasible [Fintype V] (face : V → V → F) (n : ℕ) (x : V) (p : List V) :
    feasible face n x (Finset.univ.erase x) ∅ p ↔
    p.length=n ∧ (x::p).Nodup ∧ (faces face x p).Nodup := by
  rw [feasible_iff]
  simp only [Finset.mem_erase,Finset.mem_univ,and_true,Finset.notMem_empty,List.nodup_cons]
  constructor
  · rintro ⟨hn,hp,hu,hf,_⟩
    exact ⟨hn,⟨fun hh => hu _ hh rfl,hp⟩,hf⟩
  · rintro ⟨hn,⟨hx,hp⟩,hf⟩
    exact ⟨hn,hp,fun z hz he => hx (he ▸ hz),hf,by simp⟩
end CubeDP

namespace CubeOptimal
open Finset CubeUpper

def layerCount {m d : ℕ} (p : Fin (m+1) → Vertex d) (k : ℕ) : ℕ :=
  (univ.filter (fun i => dim (edgeFaces p i) = k)).card


private theorem count_table {n : ℕ} (f : Fin n → ℕ) (k : ℕ) :
    (List.ofFn f).count k = ∑ i, if f i = k then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,Fin.sum_univ_succ,List.count_cons,ih]
    simp only [beq_iff_eq]
    exact Nat.add_comm _ _

theorem layerCount_eq_list {m d : ℕ} (p : Fin (m+1) → Vertex d) (k : ℕ) :
    layerCount p k = (List.ofFn fun i => dim (edgeFaces p i)).count k := by
  rw [count_table]
  simp [layerCount]

theorem length_by_layers {m d : ℕ} (p : Fin (m+1) → Vertex d) :
    length p = ∑ k ∈ range (d+1), (layerCount p k : ℝ) * Real.sqrt k := by
  have ht (i : Fin m) (_ : i ∈ (univ : Finset (Fin m))) :
      dim (edgeFaces p i) ∈ range (d+1) := by
    have H := (free (edgeFaces p i)).card_le_univ
    simpa [dim] using Nat.lt_succ_of_le H
  simpa [length,layerCount] using
    (sum_fiberwise_of_maps_to' ht (fun k : ℕ => Real.sqrt k)).symm

theorem lower_from_layers {m d : ℕ} (p : Fin (m+1) → Vertex d) (S : Finset ℕ)
    (hs : S ⊆ range (d+1)) : ∑ k ∈ S, (layerCount p k : ℝ) * Real.sqrt k ≤ length p := by
  rw [length_by_layers]
  exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)

def IsLongest {m d : ℕ} (p : Fin (m+1) → Vertex d) : Prop :=
  Function.Injective p ∧ Function.Injective (edgeFaces p) ∧
    ∀ (j : ℕ) (q : Fin (j+1) → Vertex d), Function.Injective q →
      Function.Injective (edgeFaces q) → length q ≤ length p

theorem longest_of_exact {m d : ℕ} (p : Fin (m+1) → Vertex d)
    (hp : Function.Injective p) (he : Function.Injective (edgeFaces p)) {L : ℝ}
    (hl : L ≤ length p)
    (hu : ∀ (j : ℕ) (q : Fin (j+1) → Vertex d), Function.Injective q →
      Function.Injective (edgeFaces q) → length q ≤ L) : length p = L ∧ IsLongest p :=
  ⟨le_antisymm (hu m p hp he) hl, hp, he, fun j q hq hqe => (hu j q hq hqe).trans hl⟩

theorem optimal_five {m : ℕ} (p : Fin (m+1) → Vertex 5)
    (hp : Function.Injective p) (he : Function.Injective (edgeFaces p))
    (h3 : layerCount p 3 = 20) (h4 : layerCount p 4 = 10) (h5 : layerCount p 5 = 1) :
    length p = Real.sqrt 5 + 20 + 20*Real.sqrt 3 ∧ IsLongest p := by
  apply longest_of_exact p hp he _ (fun _ => upper_five)
  have hh := lower_from_layers p {3,4,5} (by decide)
  norm_num [h3,h4,h5] at hh
  linarith

theorem optimal_six {m : ℕ} (p : Fin (m+1) → Vertex 6)
    (hp : Function.Injective p) (he : Function.Injective (edgeFaces p))
    (h4 : layerCount p 4 = 50) (h5 : layerCount p 5 = 12) (h6 : layerCount p 6 = 1) :
    length p = Real.sqrt 6 + 12*Real.sqrt 5 + 100 ∧ IsLongest p := by
  apply longest_of_exact p hp he _ (fun _ => upper_six)
  have hh := lower_from_layers p {4,5,6} (by decide)
  norm_num [h4,h5,h6] at hh
  linarith

theorem optimal_seven {m : ℕ} (p : Fin (m+1) → Vertex 7)
    (hp : Function.Injective p) (he : Function.Injective (edgeFaces p))
    (h4 : layerCount p 4 = 28) (h5 : layerCount p 5 = 84)
    (h6 : layerCount p 6 = 14) (h7 : layerCount p 7 = 1) :
    length p = Real.sqrt 7 + 14*Real.sqrt 6 + 84*Real.sqrt 5 + 56 ∧ IsLongest p := by
  apply longest_of_exact p hp he _ (fun _ => upper_seven)
  have hh := lower_from_layers p {4,5,6,7} (by decide)
  norm_num [h4,h5,h6,h7] at hh
  linarith

theorem optimal_eight {m : ℕ} (p : Fin (m+1) → Vertex 8)
    (hp : Function.Injective p) (he : Function.Injective (edgeFaces p))
    (h5 : layerCount p 5 = 126) (h6 : layerCount p 6 = 112)
    (h7 : layerCount p 7 = 16) (h8 : layerCount p 8 = 1) :
    length p = Real.sqrt 8 + 16*Real.sqrt 7 + 112*Real.sqrt 6 + 126*Real.sqrt 5 ∧ IsLongest p := by
  apply longest_of_exact p hp he _ (fun _ => upper_eight)
  have hh := lower_from_layers p {5,6,7,8} (by decide)
  norm_num [h5,h6,h7,h8] at hh
  linarith

end CubeOptimal

namespace CubeField
open CubeUpper

theorem field_cycle (F : Type*) [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (hsize : 1 < Fintype.card Fˣ) :
    ∃ α : Fˣ, orderOf α = Fintype.card Fˣ ∧
      Function.Bijective (fun i : Fin (Fintype.card Fˣ) => α^i.val) ∧
      ∃ δ : Fˣ, (δ:F) = 1+(α:F) ∧
        Function.Bijective (fun i : Fin (Fintype.card Fˣ) => δ * α^i.val) ∧
        ∀ i : ℕ, ((δ * α^i : Fˣ):F) = (α:F)^i + (α:F)^(i+1) := by
  obtain ⟨α,hα'⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic Fˣ)
  have hα : orderOf α = Fintype.card Fˣ := by simpa using hα'
  have h1 : (α:F) ≠ 1 := by
    intro he
    have hα1 : α = 1 := Units.ext he
    simp [← hα, hα1] at hsize
  have hδ : 1+(α:F) ≠ 0 := by
    intro he
    apply h1
    calc
      (α:F) = -1 := eq_neg_of_add_eq_zero_left (by simpa [add_comm] using he)
      _ = 1 := CharTwo.neg_eq _
  let δ : Fˣ := Units.mk0 _ hδ
  have hpow : Function.Bijective (fun i : Fin (Fintype.card Fˣ) => α^i.val) := by
    apply (Fintype.bijective_iff_injective_and_card _).2
    refine ⟨fun i j hij => Fin.ext (pow_injOn_Iio_orderOf ?_ ?_ hij), Fintype.card_fin _⟩
    · exact hα.symm ▸ i.isLt
    · exact hα.symm ▸ j.isLt
  refine ⟨α,hα,hpow,δ,rfl,?_,?_⟩
  · exact (Equiv.mulLeft δ).bijective.comp hpow
  · intro i
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, pow_succ]
    change (1+(α:F))*(α:F)^i = _
    ring

def origin (d : ℕ) : Vertex d := fun _ => false

def axis {d : ℕ} (t : Fin d) : Vertex d := fun j => decide (j=t)

def mask {d : ℕ} (v w : Vertex d) : Vertex d := fun j => xor (v j) (w j)

private theorem mask_from_face {d : ℕ} {v w s t : Vertex d} (he : face v w = face s t) :
    mask v w = mask s t := by
  funext j
  have hj := congrFun he j
  unfold face at hj
  unfold mask
  cases hv : v j <;> cases hw : w j <;> cases hs : s j <;> cases ht : t j <;> simp_all

private theorem meets_axis {d : ℕ} {t : Fin d} {v w : Vertex d}
    (hv : v ≠ origin d) (he : face v w = face (axis t) (origin d)) : v = axis t := by
  have hcoord (j : Fin d) (hj : j ≠ t) : v j = false := by
    have h := congrFun he j
    simp [face,axis,origin,hj] at h
    cases hvj : v j <;> cases hwj : w j <;> simp_all
  have ht : v t = true := by
    by_contra hn
    apply hv
    funext j
    by_cases hj : j=t
    · subst j
      simpa [origin] using (Bool.eq_false_iff.mpr hn)
    · exact hcoord j hj
  funext j
  by_cases hj : j=t
  · subst j
    simpa [axis] using ht
  · simpa [axis,hj] using hcoord j hj

theorem cut_to_origin {d : ℕ} {I : Type*} [DecidableEq I]
    (v : I → Vertex d) (next : I → I) (w : I) (t : Fin d)
    (hv : Function.Injective v) (hn : ∀ i, v i ≠ origin d) (hw : v w = axis t)
    (hm : Function.Injective (fun i => mask (v i) (v (next i)))) :
    Function.Injective (fun i => face (v i) (if i=w then origin d else v (next i))) := by
  intro i j he
  by_cases hi : i=w <;> by_cases hj : j=w
  · exact hi.trans hj.symm
  · subst i
    simp only [if_neg hj, hw] at he
    exact hv ((meets_axis (hn j) he.symm).trans hw.symm).symm
  · subst j
    simp only [if_neg hi, hw] at he
    exact hv ((meets_axis (hn i) he).trans hw.symm)
  · simp only [if_neg hi,if_neg hj] at he
    exact hm (mask_from_face he)

theorem dim_axis {d : ℕ} (t : Fin d) : dim (face (axis t) (origin d)) = 1 := by
  have he : free (face (axis t) (origin d)) = {t} := by
    ext j
    by_cases h : j=t <;> simp [free,face,axis,origin,h]
  simp [dim,he]

theorem cut_preserves_dimension {d : ℕ} {I : Type*} [DecidableEq I]
    (v : I → Vertex d) (next : I → I) (w : I) (t : Fin d)
    (hw : v w = axis t) (hcut : dim (face (v w) (v (next w))) = 1) (i : I) :
    dim (face (v i) (if i=w then origin d else v (next i))) =
      dim (face (v i) (v (next i))) := by
  by_cases h : i=w
  · subst i
    rw [if_pos rfl,hcut,hw,dim_axis]
  · rw [if_neg h]

end CubeField

namespace CubeFieldBasis
open Module CubeUpper CubeField

abbrev K (d : ℕ) := GaloisField 2 d

theorem card_units {d : ℕ} [Fintype (K d)] [DecidableEq (K d)] (hd : 2 ≤ d) :
    Fintype.card (K d)ˣ = 2^d-1 := by
  rw [Fintype.card_units,← Nat.card_eq_fintype_card,GaloisField.card 2 d (by omega)]

theorem units_large {d : ℕ} [Fintype (K d)] [DecidableEq (K d)] (hd : 2 ≤ d) :
    1 < Fintype.card (K d)ˣ := by
  rw [card_units hd]
  have h : 2^2 ≤ 2^d := Nat.pow_le_pow_right (by decide) hd
  omega

theorem adapted_basis {d : ℕ} (hd : 2 ≤ d) (δ : K d) (hδ₀ : δ ≠ 0) (hδ₁ : δ ≠ 1) :
    ∃ (b : Basis (Fin d) (ZMod 2) (K d)) (i j : Fin d), i ≠ j ∧ b i = 1 ∧ b j = δ := by
  classical
  let S : Set (K d) := {1,δ}
  have hs : LinearIndepOn (ZMod 2) id S := by
    apply (linearIndepOn_pair_iff id (Ne.symm hδ₁) (show id (1:K d) ≠ 0 by simp)).mpr
    intro a
    have ha : a = 0 ∨ a = 1 := (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) a
    rcases ha with rfl | rfl
    · simpa using hδ₀.symm
    · simpa using hδ₁.symm
  let H := hs.extend (Set.subset_univ S)
  let B : Basis H (ZMod 2) (K d) := Basis.extend hs
  let i₀ : H := ⟨1,hs.subset_extend _ (by simp [S])⟩
  let iδ : H := ⟨δ,hs.subset_extend _ (by simp [S])⟩
  let : Fintype H := Fintype.ofFinite H
  have hcard : Fintype.card H = d := (Module.finrank_eq_card_basis B).symm.trans
    (GaloisField.finrank 2 (by omega))
  let e : H ≃ Fin d := Fintype.equivFinOfCardEq hcard
  refine ⟨B.reindex e,e i₀,e iδ,?_,?_,?_⟩
  · intro he
    exact hδ₁ (congrArg Subtype.val (e.injective he)).symm
  · rw [Basis.reindex_apply,e.symm_apply_apply]
    exact Basis.extend_apply_self hs i₀
  · rw [Basis.reindex_apply,e.symm_apply_apply]
    exact Basis.extend_apply_self hs iδ

private def bit : ZMod 2 ≃ Bool where
  toFun x := decide (x=1)
  invFun b := if b then 1 else 0
  left_inv := by decide
  right_inv := by decide

private theorem bit_add : ∀ x y : ZMod 2, bit (x+y) = xor (bit x) (bit y) := by decide

theorem coordinates {d : ℕ} (hd : 2 ≤ d) (δ : K d) (hδ₀ : δ ≠ 0) (hδ₁ : δ ≠ 1) :
    ∃ (e : K d ≃ Vertex d) (i j : Fin d), i ≠ j ∧ e 0 = origin d ∧
      e 1 = axis i ∧ e δ = axis j ∧ ∀ x y, e (x+y) = mask (e x) (e y) := by
  classical
  obtain ⟨B,i,j,hij,hi,hj⟩ := adapted_basis hd δ hδ₀ hδ₁
  let e : K d ≃ Vertex d := B.equivFun.toEquiv.trans (Equiv.piCongrRight fun _ => bit)
  have hap (x : K d) (k : Fin d) : e x k = bit (B.equivFun x k) := rfl
  have haxis (k : Fin d) : e (B k) = axis k := by
    funext u
    rw [hap,B.equivFun_self]
    by_cases he : k=u <;> simp [bit,axis,he,eq_comm]
  refine ⟨e,i,j,hij,?_,hi ▸ haxis i,hj ▸ haxis j,?_⟩
  · funext k
    rw [hap,map_zero]
    change bit (0:ZMod 2) = false
    decide
  · intro x y
    funext k
    simp only [hap,map_add,Pi.add_apply,mask]
    exact bit_add _ _

end CubeFieldBasis

namespace CubeCyclePath
open CubeUpper CubeField Finset

private def supportEq (d : ℕ) : Vertex d ≃ Finset (Fin d) where
  toFun v := univ.filter (fun i => v i = true)
  invFun S := fun i => decide (i∈S)
  left_inv v := by funext i; cases h : v i <;> simp [h]
  right_inv S := by ext i; simp

private theorem supp_origin (d : ℕ) : supportEq d (origin d) = ∅ := by
  ext i; simp [supportEq,origin]

private theorem axis_ne_origin {d : ℕ} (j : Fin d) : axis j ≠ origin d := by
  intro h
  simpa [axis,origin] using congrFun h j

private theorem mask_dim {d : ℕ} (a b : Vertex d) :
    dim (face a b) = (supportEq d (mask a b)).card := by
  unfold dim
  rw [free_face]
  congr 1
  ext i
  cases ha : a i <;> cases hb : b i <;> simp [supportEq,mask,ha,hb]

private theorem axis_support {d : ℕ} (j : Fin d) : (supportEq d (axis j)).card = 1 := by
  have he : supportEq d (axis j) = {j} := by ext i; simp [supportEq,axis]
  simp [he]

private theorem length_of_census {m d : ℕ} (p : Fin (m+1) → Vertex d)
    (e : Fin m ≃ {S : Finset (Fin d) // S ≠ ∅})
    (h : ∀ i, dim (edgeFaces p i) = (e i).val.card) :
    length p = ∑ k ∈ range (d+1), (d.choose k:ℝ)*Real.sqrt k := by
  classical
  let f (S : Finset (Fin d)) := Real.sqrt (S.card:ℝ)
  have hsub : (∑ i, f (e i).val) = ∑ S : {S : Finset (Fin d) // S ≠ ∅}, f S.val :=
    e.sum_comp (fun S => f S.val)
  have hal : (∑ S : {S : Finset (Fin d) // S ≠ ∅}, f S.val) = ∑ S, f S := by
    rw [← Finset.sum_subtype (univ.filter (fun S : Finset (Fin d) => S ≠ ∅)) (by simp) f]
    apply sum_subset (filter_subset _ _)
    intro S _ hs
    have : S = ∅ := by simpa using hs
    simp [this,f]
  have hcard (k : ℕ) : (univ.filter (fun S : Finset (Fin d) => S.card = k)).card = d.choose k := by
    have he : univ.filter (fun S : Finset (Fin d) => S.card = k) =
        (univ : Finset (Fin d)).powersetCard k := by ext S; simp
    simp [he,card_powersetCard]
  have hmem (S : Finset (Fin d)) (_ : S∈(univ:Finset (Finset (Fin d)))) :
      S.card∈range (d+1) := by
    have hc := S.card_le_univ
    simp at hc
    exact mem_range.mpr (by omega)
  calc
    length p = ∑ i, f (e i).val := by unfold length; simp_rw [h]; rfl
    _ = ∑ S, f S := hsub.trans hal
    _ = _ := by
      have hf := sum_fiberwise_of_maps_to' hmem (fun k => Real.sqrt (k:ℝ))
      simpa [f,hcard,sum_const,nsmul_eq_mul] using hf.symm

private theorem layers_of_census {d m : ℕ} (p : Fin (m+1) → Vertex d)
    (e : Fin m ≃ {S : Finset (Fin d) // S ≠ ∅})
    (h : ∀ i, dim (edgeFaces p i) = (e i).val.card) (k : ℕ) (hk : 0 < k) :
    (univ.filter (fun i => dim (edgeFaces p i) = k)).card = d.choose k := by
  classical
  have he : (univ.filter (fun i => dim (edgeFaces p i) = k)).card =
      ((univ : Finset (Fin d)).powersetCard k).card := by
    apply card_bij (fun i _ => (e i).val)
    · intro i hi
      exact mem_powersetCard_univ.mpr ((h i).symm.trans (mem_filter.mp hi).2)
    · intro i _ j _ hij
      exact e.injective (Subtype.ext hij)
    · intro S hS
      have hSk := mem_powersetCard_univ.mp hS
      have hs : S ≠ ∅ := by intro h0; simp [h0] at hSk; omega
      let z : {S : Finset (Fin d) // S ≠ ∅} := ⟨S,hs⟩
      refine ⟨e.symm z,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · rw [h,e.apply_symm_apply]; exact hSk
      · rw [e.apply_symm_apply]
  simpa using he

theorem exists_path {d : ℕ} (F : Type*) [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (α : Fˣ) (hord : orderOf α = Fintype.card Fˣ) (_hsize : 1 < Fintype.card Fˣ)
    (φ : F ≃ Vertex d) (hzero : φ 0 = origin d)
    (hadd : ∀ x y, φ (x+y) = mask (φ x) (φ y))
    (a b : Fin d) (hone : φ 1 = axis a) (hdelta : φ (1+(α:F)) = axis b) :
    ∃ p : Fin (Fintype.card Fˣ+1) → Vertex d, Function.Injective p ∧
      Function.Injective (edgeFaces p) ∧
      (∀ k, 0 < k → (univ.filter (fun i => dim (edgeFaces p i) = k)).card = d.choose k) ∧
      length p = ∑ k ∈ range (d+1), (d.choose k:ℝ)*Real.sqrt k := by
  classical
  let m := Fintype.card Fˣ
  let u (i : Fin m) : Fˣ := α^(i.val+1)
  let v (x : Fˣ) : Vertex d := φ (x:F)
  let next (x : Fˣ) : Fˣ := α*x
  have hu : Function.Bijective u := by
    apply (Fintype.bijective_iff_injective_and_card _).2
    refine ⟨?_,Fintype.card_fin _⟩
    intro i j he
    change α^(i.val+1) = α^(j.val+1) at he
    simp only [pow_succ,mul_left_inj] at he
    apply Fin.ext
    exact pow_injOn_Iio_orderOf (hord.symm ▸ i.isLt) (hord.symm ▸ j.isLt) he
  have hlast (i : Fin m) : u i = 1 ↔ i.val+1 = m := by
    constructor
    · intro hi
      have hdiv := orderOf_dvd_of_pow_eq_one (show α^(i.val+1)=1 from hi)
      have hle := Nat.le_of_dvd (Nat.succ_pos i.val) hdiv
      have hm : orderOf α = m := hord
      omega
    · intro hi
      change α^(i.val+1) = 1
      rw [hi,show m = orderOf α from hord.symm,pow_orderOf_eq_one]
  have hv : Function.Injective v := fun _ _ h => Units.ext (φ.injective h)
  have hn (x : Fˣ) : v x ≠ origin d := fun h => x.ne_zero (φ.injective (h.trans hzero.symm))
  have hdn : 1+(α:F) ≠ 0 := by
    intro h
    exact axis_ne_origin b (hdelta.symm.trans ((congrArg φ h).trans hzero))
  let δ : Fˣ := Units.mk0 _ hdn
  have hm (x : Fˣ) : mask (v x) (v (next x)) = v (δ*x) := by
    rw [show mask (v x) (v (next x)) = φ ((x:F)+(α:F)*(x:F)) from (hadd _ _).symm]
    change φ _ = φ ((1+(α:F))*(x:F))
    congr 1; ring
  let p : Fin (m+1) → Vertex d := Fin.lastCases (origin d) (fun i => v (u i))
  have hpinj : Function.Injective p := by
    intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · intro _; rfl
    · simp [p,Ne.symm (hn (u _))]
    · simp [p,hn]
    · intro h
      have hh : u _ = u _ := hv (by simpa [p] using h)
      exact congrArg Fin.castSucc (hu.injective hh)
  have hsucc (i : Fin m) : p i.succ = if u i = 1 then origin d else v (next (u i)) := by
    by_cases hi : i.val + 1 = m
    · have hil : i.succ = Fin.last m := Fin.ext hi
      simp [hil,p,(hlast i).mpr hi]
    · have hlt : i.val+1 < m := by omega
      let j : Fin m := ⟨i.val+1,hlt⟩
      have hij : i.succ = j.castSucc := rfl
      rw [if_neg (fun h => hi ((hlast i).mp h)),hij]
      simp only [p,Fin.lastCases_castSucc]
      change φ ((α^((i.val+1)+1):Fˣ):F) = φ ((α*α^(i.val+1):Fˣ):F)
      rw [pow_succ',←pow_succ']
  have hedge (i : Fin m) : edgeFaces p i = face (v (u i))
      (if u i=1 then origin d else v (next (u i))) := by
    unfold edgeFaces
    rw [hsucc]
    simp [p]
  have hw : v 1 = axis a := by simpa [v] using hone
  have hdim : dim (face (v 1) (v (next 1))) = 1 := by
    rw [mask_dim,hm]
    have he : v (δ*1) = axis b := by simpa [v,δ] using hdelta
    rw [he,axis_support]
  have hinj : Function.Injective (fun x => mask (v x) (v (next x))) := by
    intro x y hh
    simpa only [hm,mul_right_inj] using hv (show v (δ*x) = v (δ*y) by simpa only [hm] using hh)
  have hface := cut_to_origin v next 1 a hv hn hw hinj
  let ψ := φ.trans (supportEq d)
  have hψ : ψ 0 = ∅ := by simpa [ψ,hzero] using supp_origin d
  let η : Fˣ ≃ {S : Finset (Fin d) // S ≠ ∅} :=
    unitsEquivNeZero.trans (ψ.subtypeEquiv (fun x => by
      change x ≠ 0 ↔ ψ x ≠ ∅
      rw [←hψ,ψ.injective.ne_iff]))
  let e := ((Equiv.ofBijective u hu).trans (Equiv.mulLeft δ)).trans η
  have hcard (i : Fin m) : dim (edgeFaces p i) = (e i).val.card := by
    rw [hedge,cut_preserves_dimension v next 1 a hw hdim,mask_dim,hm]
    rfl
  refine ⟨p,hpinj,?_,layers_of_census p e hcard,length_of_census p e hcard⟩
  intro i j h
  apply hu.injective
  apply hface
  simpa only [hedge] using h

theorem hamilton {d : ℕ} (hd : 2 ≤ d) :
    ∃ p : Fin ((2^d-1)+1) → Vertex d, Function.Injective p ∧
      Function.Injective (edgeFaces p) ∧
      (∀ k, 0 < k → (univ.filter (fun i => dim (edgeFaces p i) = k)).card = d.choose k) ∧
      length p = ∑ k ∈ range (d+1), (d.choose k:ℝ)*Real.sqrt k := by
  classical
  let F := CubeFieldBasis.K d
  let : NeZero d := ⟨by omega⟩
  let : Fintype F := Fintype.ofFinite _
  have hsize : 1 < Fintype.card Fˣ := CubeFieldBasis.units_large hd
  obtain ⟨α,hord,_,δ,hδ,_,_⟩ := CubeField.field_cycle F hsize
  have hδ₀ : 1 + (α:F) ≠ 0 := hδ ▸ δ.ne_zero
  have hδ₁ : 1 + (α:F) ≠ 1 := fun he => α.ne_zero (add_eq_left.mp he)
  obtain ⟨φ,i,j,_,hzero,hone,hdelta,hadd⟩ :=
    CubeFieldBasis.coordinates hd (1+(α:F)) hδ₀ hδ₁
  have h := exists_path F α hord hsize φ hzero hadd i j hone hdelta
  rwa [show Fintype.card Fˣ = 2^d-1 from CubeFieldBasis.card_units hd] at h

theorem hamilton_all (d : ℕ) :
    ∃ p : Fin ((2^d-1)+1) → Vertex d, Function.Injective p ∧
      Function.Injective (edgeFaces p) ∧
      (∀ k, 0 < k → (univ.filter (fun i => dim (edgeFaces p i) = k)).card = d.choose k) ∧
      length p = ∑ k ∈ range (d+1), (d.choose k:ℝ)*Real.sqrt k := by
  rcases d with _|d
  · let p : Fin ((2^0-1)+1) → Vertex 0 := fun _ => origin 0
    refine ⟨p,by decide,by decide,?_,?_⟩
    · intro k hk
      rw [Nat.choose_eq_zero_of_lt hk]
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i
      exact Fin.elim0 i
    · norm_num [length,sum_range_succ]
  rcases d with _|d
  · let p : Fin ((2^1-1)+1) → Vertex 1 := fun i _ => decide (i.val=1)
    have hdim : ∀ i, dim (edgeFaces p i) = 1 := by decide
    refine ⟨p,by decide,by decide,?_,?_⟩
    · intro k hk
      by_cases he : k=1
      · subst k; decide
      · simp [hdim,Ne.symm he,Nat.choose_eq_zero_of_lt (show 1 < k by omega)]
    · unfold length
      simp_rw [hdim]
      norm_num [sum_range_succ]
  · exact hamilton (by omega)

end CubeCyclePath

namespace CubeCertificates

open CubeUpper CubeOptimal

private def digit (data width i : ℕ) : ℕ :=
  (data >>> (width*i)) % (2^width)

private def readVertex (data d i : ℕ) : Vertex d :=
  fun j => data.testBit (d*i+j.val)

private def key {α : Type*} {d : ℕ} (toDigit : α → ℕ) (x : Fin d → α) : ℕ :=
  (List.ofFn x).foldl (fun a b => 3*a+toDigit b) 0

private def vk {d : ℕ} (x : Vertex d) : ℕ :=
  key (fun b => if b then 1 else 0) x

private def fk {d : ℕ} (x : Face d) : ℕ :=
  key (fun b => match b with | none => 2 | some true => 1 | some false => 0) x

private def invert (shifts indices width k : ℕ) : ℕ :=
  let size := 2^width
  digit indices width ((k/size + digit shifts width (k%size))%size)

private def good (data d width vs vi fs fi sizes n i : ℕ) : Bool :=
  let v := readVertex data d i
  let f := face v (readVertex data d (i+1))
  decide (invert vs vi width (vk v) = i) &&
    (decide (n ≤ i+1) || (decide (invert fs fi width (fk f) = i) &&
                         decide (dim f = digit sizes 4 i)))

private theorem checked {f : ℕ → Bool} {a n : ℕ}
    (h : ((List.range' a n).all f) = true) {i : ℕ} (hl : a ≤ i) (hr : i < a+n) : f i = true :=
  List.all_eq_true.mp h i (List.mem_range'.2 ⟨i-a,by omega,by simp; omega⟩)

private theorem join {f : ℕ → Bool} {a b c : ℕ}
    (l : ∀ i, a ≤ i → i < b → f i=true) (r : ∀ i, b ≤ i → i < c → f i=true) :
    ∀ i, a ≤ i → i < c → f i=true := by
  intro i hlo hhi
  by_cases h : i < b
  · exact l i hlo h
  · exact r i (by omega) hhi

private theorem from_check {m d data width vs vi fs fi sizes : ℕ}
    (h : ∀ i, i < m+1 → good data d width vs vi fs fi sizes (m+1) i = true) :
    let p : Fin (m+1) → Vertex d := fun i => readVertex data d i.val
    Function.Injective p ∧ Function.Injective (edgeFaces p) ∧
    ∀ i : Fin m, dim (edgeFaces p i) = digit sizes 4 i.val := by
  dsimp only
  have hv (i : Fin (m+1)) :
      invert vs vi width (vk (readVertex data d i.val)) = i.val := by
    have ht := h i.val i.isLt
    simp only [good,Bool.and_eq_true,decide_eq_true_eq] at ht
    exact ht.1
  have he (i : Fin m) :
      invert fs fi width (fk (face (readVertex data d i.val) (readVertex data d (i.val+1)))) =
      i.val ∧ dim (face (readVertex data d i.val) (readVertex data d (i.val+1))) = digit sizes 4 i.val := by
    have ht := h i.val (Nat.lt_succ_of_lt i.isLt)
    have hi : ¬m+1 ≤ i.val+1 := by omega
    simp [good,hi] at ht
    exact ht.2
  refine ⟨fun i j hij => Fin.ext ((hv i).symm.trans ((congrArg (fun x => invert vs vi width (vk x)) hij).trans (hv j))), ?_, fun i => (he i).2⟩
  intro i j hij
  exact Fin.ext ((he i).1.symm.trans ((congrArg (fun x => invert fs fi width (fk x)) hij).trans (he j).1))

private theorem layer_table {m d : ℕ} (p : Fin (m+1) → Vertex d) (sizes : ℕ)
    (he : ∀ i : Fin m, dim (edgeFaces p i) = digit sizes 4 i.val) (k : ℕ) :
    layerCount p k = ((List.range m).map (digit sizes 4)).count k := by
  rw [layerCount_eq_list,show (fun i => dim (edgeFaces p i)) = (fun i : Fin m => digit sizes 4 i.val) from funext he]
  congr 1
  apply List.ext_getElem
  · simp
  · intros
    simp




/- Path 5:
27 0 30 8 15 20 9 23 25 6 1 14 19 4 18 21
26 29 16 5 28 11 24 13 3 31 10 22 12 2 17 7
-/
private def data5 : ℕ := 0x3c44cb2be36e17c2c3baac893704d9ba68f4781b
private def vs5 : ℕ := 0x79d01c6c000001a6406170000175805540000004c245100f00000038d00c2c00002ca009200000007180144
private def vi5 : ℕ := 0x6441df01531808b6c941739320678a51c14d58348145a3dd
private def fs5 : ℕ := 0x1c6c06800190006165544d24503ce3400000000003403002802880001c0006000007006140004000002000000000
private def fi5 : ℕ := 0x545649320f29440330e24419755e74b6417023580076da
private def sizes5 : ℕ := 0x3333333333433334334443534443344

def path5 : Fin 32 → Vertex 5 := fun i => readVertex data5 5 i.val

private def good5 := good data5 5 6 vs5 vi5 fs5 fi5 sizes5 32

private theorem ck5_0 : ((List.range' 0 16).all good5) = true := by decide +kernel
private theorem ck5_16 : ((List.range' 16 16).all good5) = true := by decide +kernel

private theorem verified5 : ∀ i, i < 32 → good5 i=true := by
  have h : ∀ i, 0 ≤ i → i < 32 → good5 i=true :=
    (join (b:=16) (fun _ lo hi => checked ck5_0 lo hi) (fun _ lo hi => checked ck5_16 lo hi))
  exact fun i hi => h i (Nat.zero_le i) hi

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2400000 in
theorem cert5 : Function.Injective path5 ∧ Function.Injective (edgeFaces path5) ∧
    layerCount path5 3 = 20 ∧ layerCount path5 4 = 10 ∧ layerCount path5 5 = 1 := by
  obtain ⟨hv,hf,hd⟩ := from_check (m:=31) (d:=5) (data:=data5) (width:=6) (vs:=vs5) (vi:=vi5) (fs:=fs5) (fi:=fi5) (sizes:=sizes5) verified5
  refine ⟨hv,hf,?_⟩
  simp only [layer_table path5 sizes5 hd]
  decide +kernel

/- Path 6:
8 54 12 48 6 58 3 57 7 26 49 31 44 2 61 10
45 20 11 55 41 16 14 1 42 52 9 60 17 38 21 62
33 29 43 36 51 5 40 27 46 24 35 13 22 25 4 47
0 39 30 37 56 23 34 63 18 53 15 50 28 59 32 19
-/
private def data6 : ℕ := 0x4e0edcc8fd52fe25f895e9c0bc465636362e6e817392b761f95991f09d2a04e429dcb52d2bd0ac7f1687e43e86c0cd88
private def vs6 : ℕ := 0x7c01ebc0001e3b7221cb76c000366a01a05620182f00000005cb402c56b158054a400000014270098223008908000000203e00f1d000000000000000000000000000000000000000000000001e3a00e1b00000003464018025401426000000048880203c80f0038680000000c1600500
private def vi6 : ℕ := 0x5a50d1f6428b202e0561d16bdd136ac440512607bb70d93a22491faa0c6de0c04648a342415b93ccd2b452980032af8e286ef420d1c1d730
private def fs6 : ℕ := 0xec00000000000001d0000f1dba72000100001c000001ab400cc0016400031000002e1cb560016ac404540002900a938000992800c00024000118044840004080f823c0001d3a00d803200000000000000600002e000162c00a000000000000001300000000000000244480d0000006
private def fi6 : ℕ := 0x4ed40182aed40726295211a45a2f1cf1c8f388d8325679719666d28634754892e4133e74d84313edc62c02911057050b2016b5e82240c200
private def sizes6 : ℕ := 0x444454444454544544444544444444454454454444444544564444454444445

def path6 : Fin 64 → Vertex 6 := fun i => readVertex data6 6 i.val

private def good6 := good data6 6 7 vs6 vi6 fs6 fi6 sizes6 64

private theorem ck6_0 : ((List.range' 0 16).all good6) = true := by decide +kernel
private theorem ck6_16 : ((List.range' 16 16).all good6) = true := by decide +kernel
private theorem ck6_32 : ((List.range' 32 16).all good6) = true := by decide +kernel
private theorem ck6_48 : ((List.range' 48 16).all good6) = true := by decide +kernel

private theorem verified6 : ∀ i, i < 64 → good6 i=true := by
  have h : ∀ i, 0 ≤ i → i < 64 → good6 i=true :=
    (join (b:=32) (join (b:=16) (fun _ lo hi => checked ck6_0 lo hi) (fun _ lo hi => checked ck6_16 lo hi)) (join (b:=48) (fun _ lo hi => checked ck6_32 lo hi) (fun _ lo hi => checked ck6_48 lo hi)))
  exact fun i hi => h i (Nat.zero_le i) hi

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2400000 in
theorem cert6 : Function.Injective path6 ∧ Function.Injective (edgeFaces path6) ∧
    layerCount path6 4 = 50 ∧ layerCount path6 5 = 12 ∧ layerCount path6 6 = 1 := by
  obtain ⟨hv,hf,hd⟩ := from_check (m:=63) (d:=6) (data:=data6) (width:=7) (vs:=vs6) (vi:=vi6) (fs:=fs6) (fi:=fi6) (sizes:=sizes6) verified6
  refine ⟨hv,hf,?_⟩
  simp only [layer_table path6 sizes6 hd]
  decide +kernel

/- Path 7:
96 59 102 19 93 106 61 16 123 14 82 9 125 75 56 85
62 71 57 103 48 109 114 73 23 88 69 90 52 121 100 87
47 20 111 2 101 28 34 94 3 24 79 113 11 36 65 110
81 54 25 35 95 10 49 76 50 72 126 39 104 15 64 38
97 91 116 67 41 80 63 8 115 29 107 0 117 78 32 92
1 60 74 119 40 118 27 98 17 30 83 37 86 13 99 12
127 5 26 68 51 46 84 43 18 45 70 44 89 6 112 77
58 7 122 22 33 31 120 55 108 53 42 4 105 21 66 124
-/
private def data7 : ℕ := 0xf908ae908a9aec6fe0fa12de83ba9bc03595919692575173388682ff198c6d64b4cf11c46fb28ef29e01b88277501acef310fe82987d2de14d007e84ffa43298c455f4665b51dd0520be33cc03bc88e6505bca2faf93cb4b516c1793cb6b0cee63beaae25fd134877b20f755d2799de0
private def vs7 : ℕ := 0x7f7c297d0000007a267b7808240076750000000074730072717170006f6e000000006d6c006b2069006867000000006665006463000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006564006362000000006160005f205d005c5b000000005a590058575756005554000000005352001c06504d1a4e0000004b174c490115004746000000004544004342424100403f000000003e3d003c0f3a3d11383b3a00003534371032350d3300323100000000302f002e2d2d2c002a25000000001e17000c00
private def vi7 : ℕ := 0x386c687c261741564a670d2c2b36305840742e645a035e3343287f514f25786b371027592f654d09421c66211e2d310473153f6f347522202a3d4c790f7d245b1a7776181929133b3c7139701b62057a52356e1432450a440157072348503a5f0c0049635c6946024e6d1f1153610e541d72473e080b067e557b605d126a164b
private def fs7 : ℕ := 0x7a00000000000000770076000000000000000000007473722800007100702600000000000074731772000071000070006a006d000000006d006c0000000000696a6900000000000000000063642363620000610000600000005e5d005c5b5b59580057005655531e1d52001a510100500000004e1714124d104c4b4a4948474600460e004443420a0d00004100004008043f00003e00003d000000003d3e00003a3b000000000000003805373637003400003300000000330000323000002f00000000002e2d2c0200002b00002a000000000000000029000000000000000028000000000000000000000000000029272600000000000000000022010000
private def fi7 : ℕ := 0x4356674716350a28377e54621b0d7c4d7a335139571174121748366e141d5d4f190e061c7101275566156c1a614541317608585e2e3d6f05297502603c2d637313787d30103a233f214c205c0f695f002b0740325b262a090b5270490c647b2f4a6b685953257922183b655a2c34046a4b424624771e1f445003383e6d724e
private def sizes7 : ℕ := 0x5555454555554656556545647546555565555445555655555555555656545544455544566545455654555545555556544445545555555655554454554554555

def path7 : Fin 128 → Vertex 7 := fun i => readVertex data7 7 i.val

private def good7 := good data7 7 8 vs7 vi7 fs7 fi7 sizes7 128

private theorem ck7_0 : ((List.range' 0 16).all good7) = true := by decide +kernel
private theorem ck7_16 : ((List.range' 16 16).all good7) = true := by decide +kernel
private theorem ck7_32 : ((List.range' 32 16).all good7) = true := by decide +kernel
private theorem ck7_48 : ((List.range' 48 16).all good7) = true := by decide +kernel
private theorem ck7_64 : ((List.range' 64 16).all good7) = true := by decide +kernel
private theorem ck7_80 : ((List.range' 80 16).all good7) = true := by decide +kernel
private theorem ck7_96 : ((List.range' 96 16).all good7) = true := by decide +kernel
private theorem ck7_112 : ((List.range' 112 16).all good7) = true := by decide +kernel

private theorem verified7 : ∀ i, i < 128 → good7 i=true := by
  have h : ∀ i, 0 ≤ i → i < 128 → good7 i=true :=
    (join (b:=64) (join (b:=32) (join (b:=16) (fun _ lo hi => checked ck7_0 lo hi) (fun _ lo hi => checked ck7_16 lo hi)) (join (b:=48) (fun _ lo hi => checked ck7_32 lo hi) (fun _ lo hi => checked ck7_48 lo hi))) (join (b:=96) (join (b:=80) (fun _ lo hi => checked ck7_64 lo hi) (fun _ lo hi => checked ck7_80 lo hi)) (join (b:=112) (fun _ lo hi => checked ck7_96 lo hi) (fun _ lo hi => checked ck7_112 lo hi))))
  exact fun i hi => h i (Nat.zero_le i) hi

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2400000 in
theorem cert7 : Function.Injective path7 ∧ Function.Injective (edgeFaces path7) ∧
    layerCount path7 4 = 28 ∧ layerCount path7 5 = 84 ∧ layerCount path7 6 = 14 ∧ layerCount path7 7 = 1 := by
  obtain ⟨hv,hf,hd⟩ := from_check (m:=127) (d:=7) (data:=data7) (width:=8) (vs:=vs7) (vi:=vi7) (fs:=fs7) (fi:=fi7) (sizes:=sizes7) verified7
  refine ⟨hv,hf,?_⟩
  simp only [layer_table path7 sizes7 hd]
  decide +kernel

/- Path 8:
157 86 191 0 243 68 235 61 230 80 137 18 140 118 40 211
188 74 117 150 72 229 178 108 163 127 208 169 85 35 212 161
75 172 11 113 30 99 200 49 238 149 59 206 96 187 67 182
88 37 222 8 102 155 20 242 47 193 158 39 94 145 124 151
120 130 110 25 134 209 13 154 64 147 76 144 42 69 48 220
177 109 186 92 162 223 168 215 173 54 224 21 240 23 250 55
217 60 201 36 227 126 192 95 136 53 10 246 15 251 196 19
116 79 132 254 128 103 57 135 81 171 89 98 45 198 123 180
41 218 97 216 51 148 207 56 111 138 225 146 73 119 160 107
210 239 5 248 141 87 232 91 197 58 84 233 166 213 63 65
156 50 203 252 194 52 159 34 185 14 105 133 115 4 184 6
125 195 29 231 27 205 3 204 32 249 78 112 189 16 71 122
237 179 236 2 101 174 219 165 202 241 170 17 106 129 46 214
175 66 143 82 44 83 12 234 245 43 164 93 142 181 104 247
139 100 152 167 28 199 90 176 7 244 131 114 31 33 190 77
22 228 153 226 121 38 9 255 1 183 24 70 253 26 221 62
-/
private def data8 : ℕ := 0x3edd1afd4618b701ff092679e299e4164dbe211f7283f407b05ac71ca798648bf768b58e5da42bf5ea0c532c528f42afd62e816a11aaf1caa5dbae6502ecb3ed7a4710bd704ef920cc03cd1be71dc37d06b8047385690eb9229f34c2fccb329c413fd5a6e9543ac55be8578df805efd26ba0774992e18a6f38cf9433d861da29b47bc62d6259ab5187396780fe844f7413c4fb0ff60a35885fc07ee324c93cd937fa17f015e036add7a8dfa25cba6db1dc30452a904c93409a0dd186196e8278977c915e279ec12ff2149b6608de2558b643bb60ce3b95ee31c8631e710bac4ba1d42355a9d07fa36cb2e54896754abcd328768c128950e63deb44f300bf569d
private def vs8 : ℕ := 0x7dbe8004c24001f8fb003ddec002391800f87b800000000000000000001e440793c00c42003cde4ed1e3b5d6041f001dced000000000000000000003a1ce0073394000000001c8e300389c20000000000000000000000000000000385c0006fb78000000001badc0036db4000000000000000000000000000d81cb61ac376b00000006a0d1a8d219348000000000000000000000000001a0cf003399ad1680019e356480190c765b2800c96400000000000000000000000000031866c6620c5880000001842f6130058c00000000000000000000000000005f2f400bc5d8000000002e972005c2dc00000000000000000000000000000005bad800b55a0000000002cd640058ac000000000000000000000ab55000540256aac52ab532940024002a14c145300000000000000000000142a00008c3e0051284009d4e0003c1d002793a000000000000000000974b0012a9400000000049a480091480000000000000000000000000000011e8e4785d188d460000089442242c8643a18000000000000000000000000000008542001068200000000040a00007f3f00000000000000000000000003d9e800793c000fa7c0004c24003a9d000793c000ee7600000000000000006f37000da6c001c4e00008840006934000da6c001acd40000000000000000000000000ce6600194c80000000006331000c2600000000000000000000000000000017cbc5f06970ba5c00000b2582c830ac572b000000000000000000000000000000aa540014ca400000000051278009c26
private def vi8 : ℕ := 0x7e2c05e597f36c26f0369445a9c7ab19de35222bc0c8f3cb65442070089b0126e9a53a1c1496c08c4608c41e4d24a48c8250c075463e080b9d4b62794d40e42f05ca4d4409288ed66bb31944c64045126a749c0fea50f2690a365cbd1c21631980f40545ab536aa2a29cc48c20b0dee1901278aa67533b12288648e0a027431c48a6c1eb2d14820fbb4729f66be1be8d7c97d26401f9750630713e96675718ed2cde3bba04c14340cce665773fc643c1d09050422e339ce4e15ae834a925af4b42c472e0ccbc241d0d607002c81acf009f0fcc01a1192eb57dab02a8463ac5aa9837aacc2bf6126442e65baa1fa0c1ba85b4f20d80d20f340029ec7b52345a0d2119e0ae9572af816725721cac0e62b717609151616894041d8fa4375bc5a66e
private def fs8 : ℕ := 0x7b8000000000000000003d800000000000f2003cde4562e800005900000b0000000000002b80000f10000000000000000ef279300000003b89c00003b80000000000000000000000000000000003ac9247753a488e80000086e70039800007280000e40000000000038c00e11eb80763a6fb79badc1f8f9b6da6c801b0000035dacd56a00000d300001a434180c5a4006800000cf198000000000000000670000000000019a00003305acb6532800c8673198ac46180000006132000c0000000000000018c005f2f5782b152f97400002e400b85b8000000000016c000000000005a80000b4000016c005b8004e00000000000000000000002c400000000000000000160b01280164b111ac000af570015aac55aa800000029800005400000a70028942a010a8d469d000004c1b00000000000000009c4da6800000000000004c80038004e06d2e000000000a100000000000280000000001300000000009349801241948a411e00468552e000a00000000000118000004c000000001140a4481c008843a18000e4300400000003400004220d04000000000000003104000000000800021c008642a11068200001027804800000000000007f3b00cec003c1ecec003c9c0040000000ee0000000dc0000000e20000000006c000000000001c40072001c4e0000000000000019c000000000000000000cc6633000006833800d20000000000032800000000000000000000000033800be0000184c0000018c000000000000000000000000000005d0000000002c1480043000002800008000000
private def fi8 : ℕ := 0x5c024249278a7cd63a5d83902c865325e6a74582930d408809c4697a379aeed248e5aa66218fc4af93f0f06ae0260152ccd0dbd42e9b3db64a0b622a18aa4226aa0a2875f99c8cfc2d9e1fa2001bdd8cb0461d9d8d8601d490b14b875d2ac2f87dce6e222f4b838423855ab53a0d048905f298c64e690c55e7071b70bce442bbda0a529b4ccaa35d2b82c00099f18aab058705ec4501c4eeee16b08662b6dbf910ea59b7c2018190b964572926928e8361a1ba7f1827122a4041659e3d5e0ec9ef200b2c6c623d0b0282613b04ac834a9b4d46149830e40f662383223449818e805ca88825a0f235528a1088808aa4f369e06f0aa851e7d149e5ec373239504065a01cb03e670a0bad17dbac804b238a81ac32a3e0349d7d265ac73732dc9400
private def sizes8 : ℕ := 0x556656576565665566555666556666756655656556766565566665566555665555555655655666666566556565655656655565855755755556565555755656656665556565665555665666666655665656656555766756555565575555566567666556665575576665656567656655655756565665565666756555565666755

def path8 : Fin 256 → Vertex 8 := fun i => readVertex data8 8 i.val

private def good8 := good data8 8 9 vs8 vi8 fs8 fi8 sizes8 256

private theorem ck8_0 : ((List.range' 0 16).all good8) = true := by decide +kernel
private theorem ck8_16 : ((List.range' 16 16).all good8) = true := by decide +kernel
private theorem ck8_32 : ((List.range' 32 16).all good8) = true := by decide +kernel
private theorem ck8_48 : ((List.range' 48 16).all good8) = true := by decide +kernel
private theorem ck8_64 : ((List.range' 64 16).all good8) = true := by decide +kernel
private theorem ck8_80 : ((List.range' 80 16).all good8) = true := by decide +kernel
private theorem ck8_96 : ((List.range' 96 16).all good8) = true := by decide +kernel
private theorem ck8_112 : ((List.range' 112 16).all good8) = true := by decide +kernel
private theorem ck8_128 : ((List.range' 128 16).all good8) = true := by decide +kernel
private theorem ck8_144 : ((List.range' 144 16).all good8) = true := by decide +kernel
private theorem ck8_160 : ((List.range' 160 16).all good8) = true := by decide +kernel
private theorem ck8_176 : ((List.range' 176 16).all good8) = true := by decide +kernel
private theorem ck8_192 : ((List.range' 192 16).all good8) = true := by decide +kernel
private theorem ck8_208 : ((List.range' 208 16).all good8) = true := by decide +kernel
private theorem ck8_224 : ((List.range' 224 16).all good8) = true := by decide +kernel
private theorem ck8_240 : ((List.range' 240 16).all good8) = true := by decide +kernel

private theorem verified8 : ∀ i, i < 256 → good8 i=true := by
  have h : ∀ i, 0 ≤ i → i < 256 → good8 i=true :=
    (join (b:=128) (join (b:=64) (join (b:=32) (join (b:=16) (fun _ lo hi => checked ck8_0 lo hi) (fun _ lo hi => checked ck8_16 lo hi)) (join (b:=48) (fun _ lo hi => checked ck8_32 lo hi) (fun _ lo hi => checked ck8_48 lo hi))) (join (b:=96) (join (b:=80) (fun _ lo hi => checked ck8_64 lo hi) (fun _ lo hi => checked ck8_80 lo hi)) (join (b:=112) (fun _ lo hi => checked ck8_96 lo hi) (fun _ lo hi => checked ck8_112 lo hi)))) (join (b:=192) (join (b:=160) (join (b:=144) (fun _ lo hi => checked ck8_128 lo hi) (fun _ lo hi => checked ck8_144 lo hi)) (join (b:=176) (fun _ lo hi => checked ck8_160 lo hi) (fun _ lo hi => checked ck8_176 lo hi))) (join (b:=224) (join (b:=208) (fun _ lo hi => checked ck8_192 lo hi) (fun _ lo hi => checked ck8_208 lo hi)) (join (b:=240) (fun _ lo hi => checked ck8_224 lo hi) (fun _ lo hi => checked ck8_240 lo hi)))))
  exact fun i hi => h i (Nat.zero_le i) hi

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2400000 in
theorem cert8 : Function.Injective path8 ∧ Function.Injective (edgeFaces path8) ∧
    layerCount path8 5 = 126 ∧ layerCount path8 6 = 112 ∧ layerCount path8 7 = 16 ∧ layerCount path8 8 = 1 := by
  obtain ⟨hv,hf,hd⟩ := from_check (m:=255) (d:=8) (data:=data8) (width:=9) (vs:=vs8) (vi:=vi8) (fs:=fs8) (fi:=fi8) (sizes:=sizes8) verified8
  refine ⟨hv,hf,?_⟩
  simp only [layer_table path8 sizes8 hd]
  decide +kernel

/- Path 9:
288 23 204 272 102 507 278 505 150 427 324 446 66 415 289 348
387 86 201 119 139 375 448 115 266 121 260 227 62 329 174 467
13 482 85 186 322 236 155 370 41 460 295 112 79 392 254 277
230 297 438 27 422 347 172 307 484 409 292 26 103 153 373 442
196 379 454 24 455 108 437 10 212 123 156 418 222 298 244 67
478 179 200 273 252 262 488 403 220 369 223 436 15 184 383 48
195 268 245 326 489 146 173 81 362 134 457 116 424 342 232 285
50 327 425 90 263 160 215 361 402 317 483 276 167 333 306 216
3 472 34 332 401 430 68 51 473 190 265 70 181 366 152 110
259 109 286 128 372 251 398 33 412 241 330 255 356 75 468 74
477 354 95 308 363 464 54 509 43 510 169 198 368 141 82 447
136 118 421 202 357 176 355 93 166 325 120 279 203 313 6 337
180 283 481 84 475 21 456 101 274 73 416 349 231 411 165 92
487 30 453 19 511 7 242 428 219 132 474 423 96 439 140 127
261 88 435 80 187 294 91 429 106 500 83 44 151 382 97 154
367 148 99 318 208 37 138 496 45 451 59 502 89 394 374 65
142 49 390 237 314 137 501 280 234 385 58 205 114 388 56 194
299 209 396 53 461 305 197 296 158 225 380 159 485 378 399 124
339 508 143 497 264 243 14 480 319 384 31 400 494 405 358 440
135 315 77 290 125 459 32 410 100 408 335 170 320 57 192 111
344 161 340 42 117 131 309 250 71 506 397 352 191 69 171 52
426 4 211 28 458 381 206 256 199 40 413 228 323 61 226 257
490 39 284 491 1 498 29 291 60 462 183 449 55 450 312 343
163 346 185 386 239 25 503 168 87 300 177 267 149 338 492 311
233 334 133 364 162 469 238 404 46 144 377 12 113 282 359 129
470 249 269 499 22 419 78 433 351 35 157 336 302 321 218 229
443 5 414 9 495 240 389 246 105 130 63 0 221 270 189 371
76 445 224 345 38 493 122 301 16 107 476 11 304 471 316 214
393 18 417 350 145 365 406 376 271 182 341 178 452 47 465 2
431 8 466 188 258 207 17 126 432 463 248 391 328 213 303 210
287 420 275 360 247 331 20 486 217 36 235 310 193 444 147 504
293 72 175 281 98 441 94 164 479 353 407 64 253 434 104 395
-/
private def data9 : ℕ := 0xc59a364fd2065ec3df5217b72628cabc9125fc24f78c19b3ac48d9f305296f7b444f491f694bdab48c3be39fb03f0459f025e74811af017445fc4595556d0fbc65ada91af68425896b4f3af3005f70d610969ebda26acb837a4cb9af61cdd000fd04697b615e1ef04e780bbb72b6a832ea8274475fd893b4616f9c35f3d640d9e3471065e5202eca3bbaaa2b62169ce99bfb2a49585ac65857547dc32efc12e6b4a3abce38437e0adf9c3c91877e401f5c704fea80b887b437267450c78033afbca0e34c09aa1a2ac8abfb0637f4477d4d5067515551435837b0073405553f3064cd083967d911367687dc59b2beec807f013ff0039e708f8a3ff9533e63ef5e54fdf1c29e9431663cd1ae31a32b610e30872668eb02ea8c7d5133a76e18628e20ddb1459fb0ef862df82284ad09f18d296f4d186fc971614fe86ad696e4cbb286ccb1053fa336e60d3f6908dbd63c80fff09f143de72e29736e7aee80931232f202bdb2a78636b4a881a72cb8b9e28aa62ed8d616565694ec88df9491b70632a7fc2bfe8dba16b9a17ec5dd2575097647fd29e39c10e39f77440478db0337262dcb5234257dd9199135d91a608bb0036c4ca9aa78a78e7b92b4b5d41072d6a68e328eba2ada83a7250d6a28ab525e9a33d618c3185fd700fda37ee2dcc9fa20cfc88b2167de21bd254ded1270f6d4056d4d9c70c71af6c4dd5d532670d49333e499ab2b7a60deda52e68abfb104f3849f9829b926dd9425d157c40de9aba923e71c10f30a39f02ee8b3bb24ad83ae4873e42df5135696fcc5bf666883302f20
private def vs9 : ℕ := 0x1ff7f8007f5fc00000000007edfa001f97e000000000000000000000007d5f4001f31e5f4001f37c9ef7b8007b4757b8007b5ec00000000000000000000001e97a00079de60000000000795e4001e37880000000000000000000000000000000000000000000000000000000000000000000001db76800765d8000000000075dd6000701b80076dda0000000000765d8001d77580073dce001cd7300000000001cb728001b06b001cf7380000000001cd7300072dca0000000000000000000000000000000000000000001cb72800725c8000000000071dc66f469711bb6e80000000001b96e0006ddb6000006f5bc001bb6e80000000001b96e1af19db66b5ac00000000006adaa001a96a00000000000000000000000000000000000000000006a5a8001a76980000000001a56900019865001a96a00000000001a769800695a40019d6700066d9a00000000006659800064188006759c000000000066d9a001996600000000000000000000000000000000000000000000000000000000000000000000001916400063d8e00000000006358c0018b628000000000000000000000061d860018516d860018561181600005fc38600005fd7e000000000000000000000017b5e8005e57800000000005dd76001755d00000000000000000000000000005c971001705bc00000000016e5b4005b16b0000000000000000000000000000000016a5a56915d6759d66000005916358c54585615800000000000000000000000000000000057d5e0015d57000000000015b568005655800000000000000000000000000015655400551530015555000154510015053c00545500014f53800000000000000000529490014851c00525480005013c00511435244e511471354200000001455100050d42000000013c4ec004e93900000000004e04b4f13611d3a00000000004e538001374d800000004c12f4bc454b52d4b0000012a4a5291052749d26000000000000000000000000000000001254900048d2200000001251112048c3f4780000000485200011f478000000046117001164540000000001140f5184483b4580000000001154500044c3a42c004283242c004290941905001040c5050010440d094200041d0600000000000b82d0002c0ac0000000000fc3ec003e8f9000000000040500000ff3f80000000000fd3f0003ecfa00000000000000000000000000000000000000000000000000000003c0ef000ee3b40000000000ec3ac003a8e900000000003c4f0000ef3b800000000002a0a4000a0270000000000390e3000e2384e7398003942339800394e4384e0000df088e0000df07cd7000d63540000000000d4068d8348193580000000000d53500034cd200000000cc32c00328c900000000cc05cc7328163140000000320c7000c631400000000000000000000000000000000310c330c15304c130000000be2f4bd048bb2ecba00000000b42cc002c8b100000000002c00f2d0ae030b200000000002c4b0000af2b800000002a0a7000a629400000002a00928ca6020a129ca60000a01800288a1000a328800284a00000000000000000009c26c00268990009b2680001404000962540025c9600095250000000000000000000000000000248910009023c00000000008e234002308b0000000000000000000000000000000008a224890088721c86000002108320c0020481200000000000000000000000000000000001fc7e0007d1f000000000007a144000bc12
private def vi9 : ℕ := 0x5f82560c4535c365e4eb3eda73f80220db00c9c97acde1858b641bf1b41171808019940149510449680e44b8040d0b8395b4310d80d4e63342618c8b40869154be3a44e2506b16cc058d4f291b90254e440a827848508c361cf14d5e67949d7fc145edbb01d91628197d57227138785f70e9e9221e86ccfc0e43d02886434d906951191801dda81c8aa0c42864d256bc12074c9388510dd05229a307d52480ea15dee788d33509b178df2bd4c4a1aa7e05a1e8a22d8f20351b6552a59d993e4605704f0414524080691743c13f48c99779cd65d7a45501765d54e82c739117205c525c4475d60fc234110a29dfc555346c59e1e4734dcef6343b281ac308b77e4ee5699a70966038975adec674ff5818f1a1645413b135436d5037149139cb36dc9f3f4f6061e40550b1f5323756a5fcad648207bdda71cba7e8ec2ec012047f500e14e48e41c43340cc6383c36c7c0a9611586e78dfe76d301d0d5594d609c52771f17f5cb1f8b0490620f944119df518ae1e065321c1615dd728222a57c3b4c502c893cc1c1404c085f6285f46891812cd14cc824719f2d0c72c90f7c00c5cda9751cf349162e54d4b182235a13dda567188760b56f05f5a55660596294f46b5264ad8900db8484544691f7b5d36f9686e85849ccf52cdc2604a32953001360593e4f1fb2c5290a531298fa448c10cde77a8302f0422acbd4f5f328d751ec3856dcc05c401a99806dd078170165f247922630bf19c8414dae24d476d95d368cb465095c46f5050857c665d8f83a087551c02684704d6c4514a6f4765bd78111581c54855d2f1756e4386c5dd1756506430703182d231137452d0bdd25f42e75dc3578ce249843d5ab5b5a6380242158623cac078964002b66ce303db258875
private def fs9 : ℕ := 0x1f000000000007b48821c81015ec7adea001e97a00079c00001e6000001d9f3791e30000000000001e27bde177de0001dd001e01e1df779dd00075771db76800764000000076000000791bc777800075074001d31406a749d30000000000001d27340000000738000000073dca75dc871dc800000001c9721c771800001c50000071000000000000000000000006fc006fc006fc0000000701bf001be0000000000001bd000000000000000000007140000000001b91d0006e00000000000006dc00000000000000000001bf00000000006cdc06c4006c800000006cdae000006cdb26c5b0000001a000001af6b9ad0000000065001a7190621845e6985a021a56905b6a1a56980016000001a00000067c000019e6700067000000000000066c000000067c006780000000000000000000000000000019714c5214197655940004f64d92125976580063c000018e6358d644000018a00000625886200061d866100012000000006240061800000000000000000000000000013c4d63846601810017e0000000000001830000000184621826040000180000005fc005d97500000000005dc010017300000111785dc00000005d80000000000000000000000001705bd6e5b400000000000000000000000017300000000000000000000001775a400000005a8005a400000005a00000000000005b400000000000059800000000016300000000000016500000584000016600165000000003d00000590000000000000574005756157000000000f0000000057c000000000000000001016258560000005895400000001550000000000001575595500000001540000054c000000000000000005354c0cd4b528000d000001490000052000000000000051d46515440000050c0000142505410000000000001434f80250400000000000050000001450000000000001474e4004e00000000000004ec004ec000000000000000004d400000000000000000001344cc004c8000013100000000000013600000000000000000000000000013b4e9390f1384b1364d4004d1334a80000000000004b002001304bc000012e000004b52c0012b000000012049128474000011f00000000004940000000000000011a00123001220e915001140000047c00001120000045d164540000000000000000000000469190002d0010d4450b000000000000000428000010f000000000000036000000011300000418004180041800000000000000000424000000000000000000000000000000000010243c004010d000fe000003f4000000000000000000002b00000000000010841c00000003ed0500000410003ec003e8f9000003ecff000000000000000000003f8f00001e3bcee3b4ec3acea3a42e3a0e7000e6394003902838ce2384e037cde00026374dc070db00000368d9360d7358d535000368d200000344d033c000000033800368cc0942432ccc324c80000031c003180000000000cd344c300000000000000000000308c1300bf000002f8272f4bc2ecba2e400000b8000002dcb6000b5000002d0c4004b22c40008c00000b0004002bc0000000000b5000b42cc00000b2000002c400000002a4002a0a72a0a729824294a205ca3288a12809f000002709d00000070002709b0009825c962549624c10248002440f2400024400238000008d0008c0008d0000000000228000300602c8a0000000000228860008600000000000000021000000000000000082204081fc801fc7c1f4000007f
private def fi9 : ℕ := 0x320d425071c76e5547653f4d85c2bd037f5c92a5df6d8ac7a1ec0e00e62c6a7ecb972d955cc8f6c519689cf5e5f51f84922160314836ad11381dc174b87505341898160a53bc95269130753b7c4a866980735920f1221d9f804924145b8264797c19f425726ec2c7d02707dd57ac7f1d4c7084155d5973f901785c01640037037384e37b82a6b98a7d98f4e8be3101461c1333198791ca6f1703a471534904d55f6a1082edbe5f16c3547034d940682656ce65d13436c727c81029d14199052155764d4048d3d4f1b23c1c57dd2c33d8516de03acdd5848c5f9715049b694c20f568344012d1896842e6f45a289a34dc6c2c12b7f94266c6d5f4bf441881283a1352e358d05e8e85a4c953dc8108470a502278445adf9510f3719645145f0588775d812d4ec3491e02d2112c9155526154e220824184ce5696354183659da761186cc7d3a84042de7679af0ad284012f210652f54b49d764cca350de3471a76918e3b4360c54e59c8d10dbf578d87949d044bc45d2959406088072e9d63ed201219047cc01e1ed1bd0d5183e178947754c46cdf32dc35485777834494da30d8d0ed48105474a8a16a40808009560b27a8aa670b34f804270963d4e40c1a61cd624286213c7b181db35c692b805228506c0815b5b54e48925cca4391d065b76e87c3510c0e49f745d000def39c231dd5c3b8642d9a01580d664a47cccd19d165fcc61e8f120184218c87e8f75657b1399d6315141c6e2ac5405c0a410f81d0a6061cc618284c5c4705782dcfc43c3f280d96d1916b4451196e6a80f2b5fc078f97496f5ddac5751a0cd562382d4e0e51a002609154c86306cf27a42f22c0c3fcb17892d5254a3e966708de738f4149123056a4c04c3d9d354c92798fd1ac9300000
private def sizes9 : ℕ := 0x6666766767776666667876776767666687668676666766666876766667778667666677666668666766666666666666766666666697667666666666666676666766666678776666766677666668767666677666766666666666686676766677766666667867677667666667777786766676666676766666766677776666676776666766776667678776667666776667666676666766666777666676676766667667667667666776767786666666666676676667677666666667766766666667766766766776667666777676666676677666676666667766666766666686687687667666667877667776666666666677877776776666766667667767677666666

def path9 : Fin 512 → Vertex 9 := fun i => readVertex data9 9 i.val

private def good9 := good data9 9 10 vs9 vi9 fs9 fi9 sizes9 512

private theorem ck9_0 : ((List.range' 0 16).all good9) = true := by decide +kernel
private theorem ck9_16 : ((List.range' 16 16).all good9) = true := by decide +kernel
private theorem ck9_32 : ((List.range' 32 16).all good9) = true := by decide +kernel
private theorem ck9_48 : ((List.range' 48 16).all good9) = true := by decide +kernel
private theorem ck9_64 : ((List.range' 64 16).all good9) = true := by decide +kernel
private theorem ck9_80 : ((List.range' 80 16).all good9) = true := by decide +kernel
private theorem ck9_96 : ((List.range' 96 16).all good9) = true := by decide +kernel
private theorem ck9_112 : ((List.range' 112 16).all good9) = true := by decide +kernel
private theorem ck9_128 : ((List.range' 128 16).all good9) = true := by decide +kernel
private theorem ck9_144 : ((List.range' 144 16).all good9) = true := by decide +kernel
private theorem ck9_160 : ((List.range' 160 16).all good9) = true := by decide +kernel
private theorem ck9_176 : ((List.range' 176 16).all good9) = true := by decide +kernel
private theorem ck9_192 : ((List.range' 192 16).all good9) = true := by decide +kernel
private theorem ck9_208 : ((List.range' 208 16).all good9) = true := by decide +kernel
private theorem ck9_224 : ((List.range' 224 16).all good9) = true := by decide +kernel
private theorem ck9_240 : ((List.range' 240 16).all good9) = true := by decide +kernel
private theorem ck9_256 : ((List.range' 256 16).all good9) = true := by decide +kernel
private theorem ck9_272 : ((List.range' 272 16).all good9) = true := by decide +kernel
private theorem ck9_288 : ((List.range' 288 16).all good9) = true := by decide +kernel
private theorem ck9_304 : ((List.range' 304 16).all good9) = true := by decide +kernel
private theorem ck9_320 : ((List.range' 320 16).all good9) = true := by decide +kernel
private theorem ck9_336 : ((List.range' 336 16).all good9) = true := by decide +kernel
private theorem ck9_352 : ((List.range' 352 16).all good9) = true := by decide +kernel
private theorem ck9_368 : ((List.range' 368 16).all good9) = true := by decide +kernel
private theorem ck9_384 : ((List.range' 384 16).all good9) = true := by decide +kernel
private theorem ck9_400 : ((List.range' 400 16).all good9) = true := by decide +kernel
private theorem ck9_416 : ((List.range' 416 16).all good9) = true := by decide +kernel
private theorem ck9_432 : ((List.range' 432 16).all good9) = true := by decide +kernel
private theorem ck9_448 : ((List.range' 448 16).all good9) = true := by decide +kernel
private theorem ck9_464 : ((List.range' 464 16).all good9) = true := by decide +kernel
private theorem ck9_480 : ((List.range' 480 16).all good9) = true := by decide +kernel
private theorem ck9_496 : ((List.range' 496 16).all good9) = true := by decide +kernel

private theorem verified9 : ∀ i, i < 512 → good9 i=true := by
  have h : ∀ i, 0 ≤ i → i < 512 → good9 i=true :=
    (join (b:=256) (join (b:=128) (join (b:=64) (join (b:=32) (join (b:=16) (fun _ lo hi => checked ck9_0 lo hi) (fun _ lo hi => checked ck9_16 lo hi)) (join (b:=48) (fun _ lo hi => checked ck9_32 lo hi) (fun _ lo hi => checked ck9_48 lo hi))) (join (b:=96) (join (b:=80) (fun _ lo hi => checked ck9_64 lo hi) (fun _ lo hi => checked ck9_80 lo hi)) (join (b:=112) (fun _ lo hi => checked ck9_96 lo hi) (fun _ lo hi => checked ck9_112 lo hi)))) (join (b:=192) (join (b:=160) (join (b:=144) (fun _ lo hi => checked ck9_128 lo hi) (fun _ lo hi => checked ck9_144 lo hi)) (join (b:=176) (fun _ lo hi => checked ck9_160 lo hi) (fun _ lo hi => checked ck9_176 lo hi))) (join (b:=224) (join (b:=208) (fun _ lo hi => checked ck9_192 lo hi) (fun _ lo hi => checked ck9_208 lo hi)) (join (b:=240) (fun _ lo hi => checked ck9_224 lo hi) (fun _ lo hi => checked ck9_240 lo hi))))) (join (b:=384) (join (b:=320) (join (b:=288) (join (b:=272) (fun _ lo hi => checked ck9_256 lo hi) (fun _ lo hi => checked ck9_272 lo hi)) (join (b:=304) (fun _ lo hi => checked ck9_288 lo hi) (fun _ lo hi => checked ck9_304 lo hi))) (join (b:=352) (join (b:=336) (fun _ lo hi => checked ck9_320 lo hi) (fun _ lo hi => checked ck9_336 lo hi)) (join (b:=368) (fun _ lo hi => checked ck9_352 lo hi) (fun _ lo hi => checked ck9_368 lo hi)))) (join (b:=448) (join (b:=416) (join (b:=400) (fun _ lo hi => checked ck9_384 lo hi) (fun _ lo hi => checked ck9_400 lo hi)) (join (b:=432) (fun _ lo hi => checked ck9_416 lo hi) (fun _ lo hi => checked ck9_432 lo hi))) (join (b:=480) (join (b:=464) (fun _ lo hi => checked ck9_448 lo hi) (fun _ lo hi => checked ck9_464 lo hi)) (join (b:=496) (fun _ lo hi => checked ck9_480 lo hi) (fun _ lo hi => checked ck9_496 lo hi))))))
  exact fun i hi => h i (Nat.zero_le i) hi

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2400000 in
theorem cert9 : Function.Injective path9 ∧ Function.Injective (edgeFaces path9) ∧
    layerCount path9 6 = 348 ∧ layerCount path9 7 = 144 ∧ layerCount path9 8 = 18 ∧ layerCount path9 9 = 1 := by
  obtain ⟨hv,hf,hd⟩ := from_check (m:=511) (d:=9) (data:=data9) (width:=10) (vs:=vs9) (vi:=vi9) (fs:=fs9) (fi:=fi9) (sizes:=sizes9) verified9
  refine ⟨hv,hf,?_⟩
  simp only [layer_table path9 sizes9 hd]
  decide +kernel

end CubeCertificates

namespace CubeResult
open CubeUpper CubeGeometry CubeOptimal

theorem dp {d n : ℕ} (x : Vertex d) :
    (∀ w, bestTail n x = some w → legalTail n x w ∧
      ∀ v, legalTail n x v → tailLength x v ≤ tailLength x w) ∧
    (bestTail n x = none ↔ ¬ ∃ v, legalTail n x v) := by
  let W := fun a b : Vertex d => dist (point a) (point b)
  obtain ⟨hs, hc⟩ := CubeDP.correct face W n x (Finset.univ.erase x) ∅
  have hf (v : List (Vertex d)) := CubeDP.initial_feasible face n x v
  constructor
  · intro w hw
    refine ⟨(hf w).mp (hs w hw),?_⟩
    intro v hv
    obtain ⟨z,hz,hle⟩ := hc v ((hf v).mpr hv)
    have he : z=w := Option.some.inj (hz.symm.trans hw)
    exact he ▸ hle
  · constructor
    · rintro h ⟨v,hv⟩
      obtain ⟨_,hw,_⟩ := hc v ((hf v).mpr hv)
      change bestTail n x = some _ at hw
      simp [h] at hw
    · intro h
      cases he : bestTail n x with
      | none => rfl
      | some w => exact False.elim (h ⟨w,(hf w).mp (hs w he)⟩)

theorem realize {d m : ℕ} {L : ℝ} (p : Fin (m+1) → Vertex d) (hm : m+1=2^d)
    (hor : length p=L ∧ IsLongest p) : attained d L := by
  obtain ⟨hl,hp,he,H⟩ := hor
  refine ⟨m,p,hm,hp,(simple_iff p hp).mpr he,(length_eq p).trans hl,?_⟩
  intro j q hq hsimple
  exact (length_eq q).le.trans ((H j q hq ((simple_iff q hq).mp hsimple)).trans hl.le)

end CubeResult

open CubeOptimal CubeUpper CubeCertificates

theorem optimal_nine {m : ℕ} (p : Fin (m+1) → Vertex 9) (hp : Function.Injective p) (he : Function.Injective (edgeFaces p))
    (h6 : layerCount p 6 = 348) (h7 : layerCount p 7 = 144) (h8 : layerCount p 8 = 18) (h9 : layerCount p 9 = 1) :
    length p = 3 + 18*Real.sqrt 8 + 144*Real.sqrt 7 + 348*Real.sqrt 6 ∧ IsLongest p := by
  apply longest_of_exact p hp he _
  · intro j q hq hqe
    have H := length_le_budget q hq hqe 6
    norm_num [budget,extra,Finset.sum_range_succ,Nat.choose] at H
    linarith
  · have hh := lower_from_layers p {6,7,8,9} (by decide)
    norm_num [h6,h7,h8,h9] at hh
    linarith

end OMA.S_mo_297911

open OMA.S_mo_297911 OMA.S_mo_297911.CubeOptimal OMA.S_mo_297911.CubeCertificates

theorem OMA.solution : type_of% @OMA.S_mo_297911.main := by
  refine ⟨fun _ _ => CubeGeometry.simple_iff,?_,fun _ _ => CubeResult.dp,?_, ?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · intro d m p hp hs t
    exact (CubeGeometry.length_eq p).le.trans (CubeUpper.length_le_budget p hp ((CubeGeometry.simple_iff p hp).mp hs) t)
  · intro d
    obtain ⟨p,hp,he,hist,hl⟩ := CubeCyclePath.hamilton_all d
    exact ⟨p,hp,(CubeGeometry.simple_iff p hp).mpr he,hist,(CubeGeometry.length_eq p).trans hl⟩
  · obtain ⟨hp,he,h0,h1,h2⟩ := cert5
    exact CubeResult.realize path5 (by decide) (optimal_five _ hp he h0 h1 h2)
  · obtain ⟨hp,he,h0,h1,h2⟩ := cert6
    exact CubeResult.realize path6 (by decide) (optimal_six _ hp he h0 h1 h2)
  · obtain ⟨hp,he,h0,h1,h2,h3⟩ := cert7
    exact CubeResult.realize path7 (by decide) (optimal_seven _ hp he h0 h1 h2 h3)
  · obtain ⟨hp,he,h0,h1,h2,h3⟩ := cert8
    exact CubeResult.realize path8 (by decide) (optimal_eight _ hp he h0 h1 h2 h3)
  · obtain ⟨hp,he,h0,h1,h2,h3⟩ := cert9
    exact CubeResult.realize path9 (by decide) (optimal_nine _ hp he h0 h1 h2 h3)
