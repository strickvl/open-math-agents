import OMAStatements.S_mo_363198

namespace OMA.S_mo_363198


namespace QuadColoring
open Finset
open scoped Classical




theorem card_block (n : ℕ) : Fintype.card (Block n) = n.choose 4 := by
  simp [Block,Fintype.card_subtype,univ_filter_card_eq,card_powersetCard]

theorem card_pair (n : ℕ) : Fintype.card (Pair n) = n.choose 2 := by
  simp [Pair,Fintype.card_subtype,univ_filter_card_eq,card_powersetCard]



def star {n : ℕ} (T : Pair n) : Finset (Finset (Fin n)) :=
  (univ.powersetCard 4).filter (T.val ⊆ ·)

theorem card_star {n : ℕ} (T : Pair n) : (star T).card = (n-2).choose 2 := by
  have h := card_filter_powersetCard_subset T.val univ 4 (subset_univ _) (by simp [T.property])
  simpa [star,T.property] using h

private def starBlock {n : ℕ} {T : Pair n} (A : ↥(star T)) : Block n :=
  ⟨A.val,mem_powersetCard_univ.mp (mem_filter.mp A.property).1⟩

private theorem mem_star {n : ℕ} {T : Pair n} (A : ↥(star T)) : T.val ⊆ (starBlock A).val :=
  (mem_filter.mp A.property).2

private theorem star_inj {n m : ℕ} (c : Block n → Fin m) (hc : Good c) (T : Pair n) :
    Function.Injective (fun A : ↥(star T) => c (starBlock A)) := by
  intro A B he
  have hab : T.val ⊆ (starBlock A).val ∩ (starBlock B).val := subset_inter (mem_star A) (mem_star B)
  have h := hc (starBlock A) (starBlock B) he (T.property ▸ card_le_card hab)
  exact Subtype.ext (congrArg (fun X : Block n => X.val) h)

theorem lower {n m : ℕ} (hn : 4≤n) (c : Block n→Fin m) (hc : Good c) : (n-2).choose 2 ≤ m := by
  have he : 2 ≤ (univ : Finset (Fin n)).card := by simpa using (show 2≤n by omega)
  obtain ⟨S,_,hS⟩ := exists_subset_card_eq he
  let T : Pair n := ⟨S,hS⟩
  simpa [card_star] using Fintype.card_le_of_injective _ (star_inj c hc T)

theorem large_good {n m : ℕ} (c : Block n → Fin m) (hc : Large c) : Good c := by
  intro A B hab hinter
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hinter
  obtain ⟨T,hT,hT'⟩ := hc (c A) ⟨S,hs⟩
  exact (hT' A ⟨rfl,hS.trans inter_subset_left⟩).trans
    (hT' B ⟨hab.symm,hS.trans inter_subset_right⟩).symm

theorem equality_iff {n : ℕ} (_hn : 4 ≤ n) (c : Block n → Fin ((n-2).choose 2)) :
    Good c ↔ Large c := by
  refine ⟨?_,large_good c⟩
  intro hc j T
  have hinj := star_inj c hc T
  have hbij := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hinj,by simp [card_star]⟩
  obtain ⟨A,hA⟩ := hbij.surjective j
  refine ⟨starBlock A,⟨hA,mem_star A⟩,?_⟩
  intro B hB
  exact hc B (starBlock A) (hB.1.trans hA.symm)
    (T.property ▸ card_le_card (subset_inter hB.2 (mem_star A)))

theorem class_incidence {n m : ℕ} (c : Block n → Fin m) (hc : Large c) (j : Fin m)
    (S : Finset (Fin n)) (hS : S.card ≤ 2) :
    (univ.filter (fun A : Block n => c A=j ∧ S⊆A.val)).card * (4-S.card).choose (2-S.card) =
    (n-S.card).choose (2-S.card) := by
  classical
  let Bs := univ.filter (fun A : Block n => c A=j ∧ S⊆A.val)
  let Ts := (univ.powersetCard 2).filter (S ⊆ ·)
  have hb (A : Block n) (hA : A∈Bs) :
      (Ts.filter (· ⊆ A.val)).card = (4-S.card).choose (2-S.card) := by
    have he : Ts.filter (· ⊆ A.val) = (A.val.powersetCard 2).filter (S ⊆ ·) := by
      ext T
      simp only [Ts,mem_filter,mem_powersetCard,subset_univ,true_and]
      tauto
    rw [he,card_filter_powersetCard_subset _ _ _ (mem_filter.mp hA).2.2 hS,A.property]
  have ht (T : Finset (Fin n)) (hT : T∈Ts) :
      (Bs.filter (fun A => T⊆A.val)).card = 1 := by
    have hcard := mem_powersetCard_univ.mp (mem_filter.mp hT).1
    have hST := (mem_filter.mp hT).2
    obtain ⟨B,⟨hBj,hBT⟩,huniq⟩ := hc j ⟨T,hcard⟩
    have he : Bs.filter (fun A => T ⊆ A.val) = {B} := by
      ext A
      simp only [Bs,mem_filter,mem_univ,true_and,mem_singleton]
      constructor
      · rintro ⟨⟨hAj,_⟩,hAT⟩
        exact huniq A ⟨hAj,hAT⟩
      · rintro rfl
        exact ⟨⟨hBj,hST.trans hBT⟩,hBT⟩
    simp [he]
  calc
    _ = ∑ A ∈ Bs, ∑ T ∈ Ts, if T ⊆ A.val then 1 else 0 := by
      calc _ = ∑ _A ∈ Bs, (4-S.card).choose (2-S.card) := by simp [Bs]
           _ = _ := by refine sum_congr rfl fun A hA => ?_; rw [sum_boole,hb A hA]; rfl
    _ = ∑ T ∈ Ts, ∑ A ∈ Bs, if T ⊆ A.val then 1 else 0 := sum_comm
    _ = Ts.card := by
      calc _ = ∑ _T ∈ Ts, 1 := by refine sum_congr rfl fun T hT => ?_; rw [sum_boole,ht T hT]; rfl
           _ = _ := by simp
    _ = _ := by simpa [Ts] using card_filter_powersetCard_subset S univ 2 (subset_univ _) hS

theorem admissible {n m : ℕ} (hn : 4 ≤ n) (c : Block n → Fin m) (hc : Large c) (j : Fin m) :
    n % 12 = 1 ∨ n % 12 = 4 := by
  classical
  let x : Fin n := ⟨0,by omega⟩
  have h0 := class_incidence c hc j ∅ (by simp)
  have h1 := class_incidence c hc j {x} (by simp)
  have ha : 6 ∣ n.choose 2 := by
    use (univ.filter (fun A : Block n => c A=j)).card
    simpa [Nat.choose,Nat.mul_comm] using h0.symm
  have hb : 3 ∣ n-1 := by
    use (univ.filter (fun A : Block n => c A=j ∧ x∈A.val)).card
    simpa [Nat.mul_comm] using h1.symm
  have he : n.choose 2 * 2 = n*(n-1) := by
    rw [Nat.choose_two_right,Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self n)]
  have h4 : (n*(n-1))%4 = 0 := by omega
  rw [Nat.mul_mod] at h4
  have hr : n%12=1 ∨ n%12=4 ∨ n%12=7 ∨ n%12=10 := by omega
  rcases hr with h|h|h|h
  · exact Or.inl h
  · exact Or.inr h
  · rw [show n%4=3 by omega,show (n-1)%4=2 by omega] at h4
    contradiction
  · rw [show n%4=2 by omega,show (n-1)%4=1 by omega] at h4
    contradiction

theorem equality_admissible {n : ℕ} (hn : 4 ≤ n)
    (c : Block n → Fin ((n-2).choose 2)) (hc : Good c) : n%12=1 ∨ n%12=4 :=
  admissible hn c ((equality_iff hn c).mp hc) ⟨0,Nat.choose_pos (by omega)⟩

end QuadColoring



namespace QuadColoring
open Finset

theorem degree_le {n : ℕ} (F : Finset (Block n))
    (hF : ∀ A ∈ F, ∀ B ∈ F, 2 ≤ (A.val ∩ B.val).card → A = B) (v : Fin n) :
    (F.filter (fun A => v ∈ A.val)).card ≤ (n-1)/3 := by
  classical
  let G := F.filter (fun A => v ∈ A.val)
  have hd : (G : Set (Block n)).PairwiseDisjoint (fun A => A.val.erase v) := by
    intro A hA B hB hne
    obtain ⟨hAF,hvA⟩ := Finset.mem_filter.mp hA
    obtain ⟨hBF,hvB⟩ := Finset.mem_filter.mp hB
    apply Finset.disjoint_left.mpr
    intro x hxA hxB
    obtain ⟨hxv,hxA⟩ := Finset.mem_erase.mp hxA
    obtain ⟨_,hxB⟩ := Finset.mem_erase.mp hxB
    have hs : ({x,v} : Finset (Fin n)) ⊆ A.val ∩ B.val := by
      simpa [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
        And.intro (Finset.mem_inter.mpr ⟨hxA,hxB⟩) (Finset.mem_inter.mpr ⟨hvA,hvB⟩)
    exact hne (hF A hAF B hBF (by simpa [hxv] using Finset.card_le_card hs))
  have hs : G.biUnion (fun A => A.val.erase v) ⊆ Finset.univ.erase v := by
    intro x hx
    obtain ⟨A,_,hxA⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxA).1, Finset.mem_univ _⟩
  have hcard (A : Block n) (hA : A ∈ G) : (A.val.erase v).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hA).2, A.property]
  have hh := Finset.card_le_card hs
  rw [Finset.card_biUnion hd, Finset.sum_const_nat hcard, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ,Fintype.card_fin] at hh
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 3)).2 hh

theorem packing_bound {n : ℕ} (F : Finset (Block n))
    (hF : ∀ A ∈ F, ∀ B ∈ F, 2 ≤ (A.val ∩ B.val).card → A = B) :
    F.card ≤ n*((n-1)/3)/4 := by
  classical
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).2
  have hc (A : Block n) : (∑ v : Fin n, if v ∈ A.val then 1 else 0) = 4 := by
    simpa only [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter] using A.property
  calc
    F.card * 4 = ∑ A ∈ F, ∑ v : Fin n, if v ∈ A.val then 1 else 0 :=
      (Finset.sum_const_nat fun A _ => hc A).symm
    _ = ∑ v : Fin n, (F.filter (fun A => v ∈ A.val)).card := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_boole, Nat.cast_id]
    _ ≤ ∑ _v : Fin n, (n-1)/3 := Finset.sum_le_sum fun v _ => degree_le F hF v
    _ = _ := by simp

theorem coloring_packing_bound {n m : ℕ} (c : Block n → Fin m) (hc : Good c) :
    n.choose 4 ≤ m*(n*((n-1)/3)/4) := by
  classical
  have h (k : Fin m) :
      ((Finset.univ : Finset (Block n)).filter (fun A => c A = k)).card ≤ n*((n-1)/3)/4 := by
    apply packing_bound
    intro A hA B hB
    exact hc A B ((Finset.mem_filter.mp hA).2.trans (Finset.mem_filter.mp hB).2.symm)
  calc
    n.choose 4 = (Finset.univ : Finset (Block n)).card := by
      rw [Finset.card_univ, Fintype.card_finset_len, Fintype.card_fin]
    _ = ∑ k : Fin m, ((Finset.univ : Finset (Block n)).filter (fun A => c A = k)).card :=
      Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
    _ ≤ ∑ _k : Fin m, n*((n-1)/3)/4 := Finset.sum_le_sum fun k _ => h k
    _ = _ := by simp


theorem coloring_residue_bounds {n m : ℕ} (hn : 4 ≤ n) (c : Block n → Fin m) (hc : Good c) :
    (n % 3 = 0 → (n-1)*(n-2) ≤ 2*m) ∧
    (n % 3 = 2 → (n-1)*(n-3) ≤ 2*m) := by
  have ht := Nat.descFactorial_eq_factorial_mul_choose n 4
  norm_num [Nat.descFactorial, Nat.factorial] at ht
  have hu := coloring_packing_bound c hc
  have hfloor := Nat.div_mul_le_self (n*((n-1)/3)) 4
  have hx : n*((n-1)*(n-2)*(n-3)) ≤ n*(2*m*(3*((n-1)/3))) := calc
    _ = 24 * n.choose 4 := by rw [← ht]; ring
    _ ≤ 24 * (m*(n*((n-1)/3)/4)) := Nat.mul_le_mul_left _ hu
    _ = 6*m*((n*((n-1)/3)/4)*4) := by ring
    _ ≤ 6*m*(n*((n-1)/3)) := Nat.mul_le_mul_left _ hfloor
    _ = _ := by ring
  have hy := (mul_le_mul_iff_of_pos_left (show 0<n by omega)).mp hx
  constructor
  · intro hr
    have h : 3*((n-1)/3) = n-3 := by omega
    rw [h] at hy
    exact (mul_le_mul_iff_of_pos_right (show 0<n-3 by omega)).mp hy
  · intro hr
    have h : 3*((n-1)/3) = n-2 := by omega
    rw [h, show (n-1)*(n-2)*(n-3) = (n-1)*(n-3)*(n-2) by ring] at hy
    exact (mul_le_mul_iff_of_pos_right (show 0<n-2 by omega)).mp hy

end QuadColoring



namespace QuadColoring
open Finset

theorem block_pair_count {n : ℕ} (F : Finset (Block n))
    (hF : ∀ A ∈ F, ∀ B ∈ F, 2 ≤ (A.val ∩ B.val).card → A = B) :
    let d (v : Fin n) := (F.filter fun A => v ∈ A.val).card
    (∑ v, d v) = 4*F.card ∧ (∑ v, (d v).choose 2) ≤ F.card.choose 2 := by
  classical
  let G (v : Fin n) := F.filter (fun A => v ∈ A.val)
  change (∑ v, (G v).card) = 4*F.card ∧ (∑ v, (G v).card.choose 2) ≤ F.card.choose 2
  constructor
  · calc
      _ = ∑ v : Fin n, ∑ A ∈ F, if v ∈ A.val then 1 else 0 := by
        simp only [G,Finset.sum_boole,Nat.cast_id]
      _ = ∑ A ∈ F, ∑ v : Fin n, if v ∈ A.val then 1 else 0 := Finset.sum_comm
      _ = _ := by
        simp only [Finset.sum_boole,Nat.cast_id,Finset.filter_mem_eq_inter,Finset.univ_inter]
        rw [Finset.sum_const_nat (fun (A : Block n) (_ : A ∈ F) => A.property),mul_comm]
  · let P (v : Fin n) := (G v).powersetCard 2
    have hd : ((univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint P := by
      intro v _ w _ hvw
      apply Finset.disjoint_left.mpr
      intro T hv hw
      obtain ⟨hTv,hT⟩ := Finset.mem_powersetCard.mp hv
      obtain ⟨hTw,_⟩ := Finset.mem_powersetCard.mp hw
      obtain ⟨A,hA,B,hB,hAB⟩ := Finset.one_lt_card.mp (show 1 < T.card by omega)
      obtain ⟨hAF,hAv⟩ := Finset.mem_filter.mp (hTv hA)
      obtain ⟨hBF,hBv⟩ := Finset.mem_filter.mp (hTv hB)
      have hAw := (Finset.mem_filter.mp (hTw hA)).2
      have hBw := (Finset.mem_filter.mp (hTw hB)).2
      have hs : ({v,w} : Finset (Fin n)) ⊆ A.val ∩ B.val := by
        simpa [Finset.insert_subset_iff,Finset.singleton_subset_iff] using
          And.intro (Finset.mem_inter.mpr ⟨hAv,hBv⟩) (Finset.mem_inter.mpr ⟨hAw,hBw⟩)
      exact hAB (hF A hAF B hBF (by simpa [hvw] using Finset.card_le_card hs))
    have hs : univ.biUnion P ⊆ F.powersetCard 2 := by
      intro T hT
      obtain ⟨v,_,hv⟩ := Finset.mem_biUnion.mp hT
      obtain ⟨hTv,hc⟩ := Finset.mem_powersetCard.mp hv
      exact Finset.mem_powersetCard.mpr ⟨hTv.trans (Finset.filter_subset _ _),hc⟩
    have hb := Finset.card_le_card hs
    simpa only [Finset.card_biUnion hd,P,Finset.card_powersetCard] using hb

private theorem tangents (d : ℕ) : d ≤ d.choose 2 + 1 ∧ 2*d ≤ d.choose 2+3 := by
  induction d with
  | zero => decide
  | succ d ih =>
    by_cases hd : d < 2
    · interval_cases d <;> decide
    · rw [show 2=1+1 from rfl, Nat.choose_succ_succ,Nat.choose_one_right]
      change d+1 ≤ d+d.choose 2+1 ∧ 2*(d+1) ≤ d+d.choose 2+3
      omega

theorem intersection_bounds {n : ℕ} (F : Finset (Block n))
    (hF : ∀ A ∈ F, ∀ B ∈ F, 2 ≤ (A.val ∩ B.val).card → A = B) :
    4*F.card ≤ F.card.choose 2 + n ∧ 8*F.card ≤ F.card.choose 2 + 3*n := by
  classical
  let d (v : Fin n) := (F.filter (fun A => v ∈ A.val)).card
  obtain ⟨hs,hp⟩ := block_pair_count F hF
  change (∑ v, d v) = 4*F.card at hs
  change (∑ v, (d v).choose 2) ≤ F.card.choose 2 at hp
  have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin n))) (fun v _ => (tangents (d v)).1)
  have h2 := Finset.sum_le_sum (s := (univ : Finset (Fin n))) (fun v _ => (tangents (d v)).2)
  simp only [Finset.sum_add_distrib, Finset.sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    mul_one, ← Finset.mul_sum,hs] at h1 h2
  omega

theorem class_bound_of_intersections {n k : ℕ} (F : Finset (Block n))
    (hF : ∀ A ∈ F, ∀ B ∈ F, 2 ≤ (A.val ∩ B.val).card → A = B)
    (hk : (k+1).choose 2+n < 4*(k+1) ∨ (k+1).choose 2+3*n < 8*(k+1)) : F.card ≤ k := by
  by_contra! h
  obtain ⟨H,hHF,hH⟩ := Finset.exists_subset_card_eq h
  have hb := intersection_bounds H (fun A hA B hB => hF A (hHF hA) B (hHF hB))
  change H.card = k+1 at hH
  rw [hH] at hb
  omega

theorem coloring_intersections {n k m : ℕ} (c : Block n → Fin m) (hc : Good c)
    (hk : (k+1).choose 2+n < 4*(k+1) ∨ (k+1).choose 2+3*n < 8*(k+1)) :
    n.choose 4 ≤ m*k := by
  classical
  calc
    n.choose 4 = (Finset.univ : Finset (Block n)).card := by
      rw [Finset.card_univ,Fintype.card_finset_len,Fintype.card_fin]
    _ = ∑ j : Fin m, (univ.filter (fun A => c A = j)).card :=
      Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
    _ ≤ ∑ _j : Fin m, k := by
      apply Finset.sum_le_sum
      intro j _
      apply class_bound_of_intersections _ _ hk
      intro A hA B hB
      exact hc A B ((Finset.mem_filter.mp hA).2.trans (Finset.mem_filter.mp hB).2.symm)
    _ = _ := by simp

theorem lower_eight {m : ℕ} (c : Block 8 → Fin m) (hc : Good c) : 35 ≤ m := by
  have h := coloring_intersections (k:=2) c hc (by decide)
  norm_num [Nat.choose] at h
  omega

theorem lower_nine {m : ℕ} (c : Block 9 → Fin m) (hc : Good c) : 42 ≤ m := by
  have h := coloring_intersections (k:=3) c hc (by decide)
  norm_num [Nat.choose] at h
  omega

theorem lower_ten {m : ℕ} (c : Block 10 → Fin m) (hc : Good c) : 42 ≤ m := by
  have h := coloring_intersections (k:=5) c hc (by decide)
  norm_num [Nat.choose] at h
  omega

theorem lower_eleven {m : ℕ} (c : Block 11 → Fin m) (hc : Good c) : 55 ≤ m := by
  have h := coloring_intersections (k:=6) c hc (by decide)
  norm_num [Nat.choose] at h
  omega

end QuadColoring



namespace QuadColoring
open Finset







def mapBlock {n N : ℕ} (f : Fin n ↪ Fin N) (A : Block n) : Block N :=
  ⟨A.val.map f, by simp [A.property]⟩

theorem restrict_good {n N m : ℕ} (f : Fin n ↪ Fin N) (c : Block N → Fin m) (hc : Good c) :
    Good (fun A : Block n => c (mapBlock f A)) := by
  intro A B hab hinter
  have hm : 2 ≤ ((mapBlock f A).val ∩ (mapBlock f B).val).card := by
    simpa only [mapBlock,←map_inter,card_map] using hinter
  have he := hc _ _ hab hm
  exact Subtype.ext (Finset.map_injective f (congrArg (fun X : Block N => X.val) he))

theorem restrict_feasible {n N m : ℕ} (hn : n ≤ N) : Feasible N m → Feasible n m := by
  rintro ⟨c,hc⟩
  exact ⟨_,restrict_good (Fin.castLEEmb hn) c hc⟩

theorem extend_colors {n m M : ℕ} (h : m ≤ M) : Feasible n m → Feasible n M := by
  rintro ⟨c,hc⟩
  let f := Fin.castLEEmb h
  exact ⟨fun A => f (c A),fun A B hh => hc A B (f.injective hh)⟩

theorem exact_of_large {n : ℕ} (hn : 4 ≤ n) (hL : LargeAt n) : Minimum n ((n-2).choose 2) := by
  obtain ⟨c,hc⟩ := hL
  exact ⟨⟨c,large_good c hc⟩,fun _ ⟨b,hb⟩ => lower hn b hb⟩

theorem successor_exact {n : ℕ} (hn : 4 ≤ n) (hr : n % 3 = 0) (hL : LargeAt (n+1)) :
    Minimum n ((n-1).choose 2) := by
  have hN := (exact_of_large (n:=n+1) (by omega) hL).1
  rw [show n+1-2 = n-1 by omega] at hN
  refine ⟨restrict_feasible (by omega : n ≤ n+1) hN,?_⟩
  rintro m ⟨c,hc⟩
  have h := (coloring_residue_bounds hn c hc).1 hr
  rw [Nat.choose_two_right,show n-1-1 = n-2 by omega]
  omega

theorem minimum_le_of_feasible {n M : ℕ} (h : Feasible n M) : ∃ m, Minimum n m ∧ m≤M := by
  classical
  let h' : ∃ m, Feasible n m := ⟨M,h⟩
  exact ⟨Nat.find h',⟨Nat.find_spec h',fun _ hm => Nat.find_min' h' hm⟩,Nat.find_min' h' h⟩

theorem next_admissible (n : ℕ) :
    ∃ N, n ≤ N ∧ N ≤ n+8 ∧ (N%12=1 ∨ N%12=4) := by
  by_cases h1 : n%12 ≤ 1
  · exact ⟨12*(n/12)+1,by omega,by omega,Or.inl (by omega)⟩
  by_cases h4 : n%12 ≤ 4
  · exact ⟨12*(n/12)+4,by omega,by omega,Or.inr (by omega)⟩
  · exact ⟨12*(n/12)+13,by omega,by omega,Or.inl (by omega)⟩

theorem keevash_transfer {N₀ : ℕ}
    (hK : ∀ N, N₀ ≤ N → (N%12=1 ∨ N%12=4) → LargeAt N)
    (n : ℕ) (hn : 4 ≤ n) (hn₀ : N₀ ≤ n) :
    (∃ m, Minimum n m ∧ (n-2).choose 2 ≤ m ∧ m ≤ (n+6).choose 2) ∧
    ((n%12=1 ∨ n%12=4) → Minimum n ((n-2).choose 2)) ∧
    ((n%12=0 ∨ n%12=3) → Minimum n ((n-1).choose 2)) := by
  obtain ⟨N,hN,hspan,hr⟩ := next_admissible n
  have hgood := (exact_of_large (hn.trans hN) (hK N (hn₀.trans hN) hr)).1
  obtain ⟨m,hm,hbound⟩ := minimum_le_of_feasible (restrict_feasible hN hgood)
  refine ⟨⟨m,hm,?_,hbound.trans (Nat.choose_le_choose 2 (by omega))⟩,
    fun h => exact_of_large hn (hK n hn₀ h),?_⟩
  · obtain ⟨c,hc⟩ := hm.1
    exact lower hn c hc
  · intro h
    exact successor_exact hn (by omega) (hK (n+1) (by omega) (by omega))

end QuadColoring



namespace QuadCert
open Finset QuadColoring

private def digit (data width index : ℕ) : ℕ := (data >>> (width*index)) % (2^width)

private def row (n data i : ℕ) : Finset (Fin n) :=
  ((List.ofFn (fun j : Fin 4 => digit data 4 (4*i+j.val))).filterMap
    (fun x => if h : x < n then some (⟨x,h⟩ : Fin n) else none)).toFinset

private def key {n : ℕ} (A : Finset (Fin n)) : ℕ := ∑ x ∈ A, 2^x.val

private def invert (shifts back width k : ℕ) : ℕ :=
  let size := 2^width
  digit back width ((k/size + digit shifts width (k%size))%size)

private def check (n b data shifts back width i : ℕ) : Bool :=
  let A := row n data i
  decide (A.card=4) && decide (invert shifts back width (key A)=i) &&
    (List.range b).all (fun j => decide (i = i/b*b+j ∨ (A ∩ row n data (i/b*b+j)).card≤1))

private theorem verified {n m b data shifts back width : ℕ} (hb : 0<b)
    (hcard : m*b = n.choose 4)
    (h : ∀ i, i < m * b → check n b data shifts back width i=true) : ∃ c : Block n → Fin m, Good c := by
  have hv (i : Fin (m*b)) : (row n data i.val).card=4 ∧
      invert shifts back width (key (row n data i.val))=i.val ∧
      ∀ j : ℕ, j<b → i.val = i.val/b*b+j ∨
        ((row n data i.val) ∩ (row n data (i.val/b*b+j))).card≤1 := by
    have H := h i.val i.isLt
    simpa only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,and_assoc] using H
  let f : Fin (m*b) → Block n := fun i => ⟨row n data i.val,(hv i).1⟩
  have inj : Function.Injective f := by
    intro i j he
    have heq := congrArg (fun A : Block n => invert shifts back width (key A.val)) he
    change invert shifts back width (key (row n data i.val)) = invert shifts back width (key (row n data j.val)) at heq
    exact Fin.ext ((hv i).2.1.symm.trans (heq.trans (hv j).2.1))
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by rw [Fintype.card_fin,card_block,hcard]⟩
  let e := Equiv.ofBijective f bij
  let col : Fin (m*b) → Fin m := fun i => ⟨i.val/b,(Nat.div_lt_iff_lt_mul hb).mpr i.isLt⟩
  refine ⟨fun A => col (e.symm A), ?_⟩
  intro A B
  obtain ⟨i,rfl⟩ := e.surjective A
  obtain ⟨j,rfl⟩ := e.surjective B
  intro he hsize
  simp only [Equiv.symm_apply_apply] at he
  have hd : i.val/b=j.val/b := congrArg Fin.val he
  have hr := (hv i).2.2 (j.val%b) (Nat.mod_lt _ hb)
  rw [hd,Nat.mul_comm (j.val/b) b,Nat.div_add_mod] at hr
  rcases hr with eq | small
  · exact congrArg e (Fin.ext eq)
  · change 2 ≤ ((row n data i.val) ∩ (row n data j.val)).card at hsize
    omega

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



private def data10 : ℕ := 0x763294318521965087406532876194218540973076528541932196408730987285316421754096309642985173218760543086549761432175309820543276419831865097209532865197416430872098746431952185307620987665317421943085207543964187219830652075329541863198706420976554319821864073208753965184219740632097548653762143209810984375428621653097109862743265419530871095428632875174309610654398429731752086108754986353219420761086529432874176309510654298327431976085109743854263219860751098649753832174206510987386427651532094109654876375219320841095438752962186307410985476539721832064109643975287318620541086439762542187509310976387426521954083109875963286415420731076548732984195206310764396529871842053108764853297519620431096538762754184309210985397427631654082108765643295319840721097648432753198506210986597328431764052108743985296317650421085437642986197503210
private def shift10 : ℕ := 0xd100000000000000d0000000cf00cecd6e00000000000000cc000000cb00cac96c000000c800c7c66a00c5c468c36664bf00000000000000c1000000c000bfbe62000000bd00bcbb6000bab95eb85c5ab4000000b600b5b45800b3b256b15452ad00afae50ad4e4ca9ab4a48a746a6a50000000000000000a7000000a600a5a444000000a300a2a14200a09f409e3e3c9a0000009c009b9a3a00999838973634930095943293302e8f912c2a8d288c8b000000008d008c8b26008a8924882220840086851e841c1a808218167e147d7c00007e7d127c100e787a0c0a7608757400000604730272710000706f006e000000
private def back10 : ℕ := 0x3149c757062c03b20bd11b6a89a56ea49f8520bf9a11b552745f36806679a25b4ba9bb91325914c22a9777687f1acca383399b5a0e17a8abc096465e618c2d710f810260b394b93e33414a7056281d0a08bc10b688238605762f1567b19c93b487951813273b533f21b7cb65ba8b725d90444e257a013d63091c3aac6b8dcd0d307543c8c3489dafaa827d54b8228a2b6d8fadceb04540bd589e34c492357b0798be4c4d84244278734f047c6299c638c9ae2616c17ea6a7cf2ea069646c12d00ca11fca8e6f295550c55c51473c371e1900
private def check10 := check 10 5 data10 shift10 back10 8
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block10_0 : ∀ i, 0 ≤ i → i < 12 → check10 i=true := fun t => checked (i:=t) (a:=0) (n:=12) (by decide : ((List.range' 0 12).all check10)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block10_12 : ∀ i, 12 ≤ i → i < 24 → check10 i=true := fun t => checked (i:=t) (a:=12) (n:=12) (by decide : ((List.range' 12 12).all check10)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block10_24 : ∀ i, 24 ≤ i → i < 36 → check10 i=true := fun t => checked (i:=t) (a:=24) (n:=12) (by decide : ((List.range' 24 12).all check10)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block10_36 : ∀ i, 36 ≤ i → i < 48 → check10 i=true := fun t => checked (i:=t) (a:=36) (n:=12) (by decide : ((List.range' 36 12).all check10)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block10_48 : ∀ i, 48 ≤ i → i < 60 → check10 i=true := fun t => checked (i:=t) (a:=48) (n:=12) (by decide : ((List.range' 48 12).all check10)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block10_60 : ∀ i, 60 ≤ i → i < 72 → check10 i=true := fun t => checked (i:=t) (a:=60) (n:=12) (by decide : ((List.range' 60 12).all check10)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block10_72 : ∀ i, 72 ≤ i → i < 84 → check10 i=true := fun t => checked (i:=t) (a:=72) (n:=12) (by decide : ((List.range' 72 12).all check10)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block10_84 : ∀ i, 84 ≤ i → i < 96 → check10 i=true := fun t => checked (i:=t) (a:=84) (n:=12) (by decide : ((List.range' 84 12).all check10)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block10_96 : ∀ i, 96 ≤ i → i < 108 → check10 i=true := fun t => checked (i:=t) (a:=96) (n:=12) (by decide : ((List.range' 96 12).all check10)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block10_108 : ∀ i, 108 ≤ i → i < 120 → check10 i=true := fun t => checked (i:=t) (a:=108) (n:=12) (by decide : ((List.range' 108 12).all check10)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block10_120 : ∀ i, 120 ≤ i → i < 132 → check10 i=true := fun t => checked (i:=t) (a:=120) (n:=12) (by decide : ((List.range' 120 12).all check10)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block10_132 : ∀ i, 132 ≤ i → i < 144 → check10 i=true := fun t => checked (i:=t) (a:=132) (n:=12) (by decide : ((List.range' 132 12).all check10)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block10_144 : ∀ i, 144 ≤ i → i < 156 → check10 i=true := fun t => checked (i:=t) (a:=144) (n:=12) (by decide : ((List.range' 144 12).all check10)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block10_156 : ∀ i, 156 ≤ i → i < 168 → check10 i=true := fun t => checked (i:=t) (a:=156) (n:=12) (by decide : ((List.range' 156 12).all check10)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block10_168 : ∀ i, 168 ≤ i → i < 180 → check10 i=true := fun t => checked (i:=t) (a:=168) (n:=12) (by decide : ((List.range' 168 12).all check10)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block10_180 : ∀ i, 180 ≤ i → i < 192 → check10 i=true := fun t => checked (i:=t) (a:=180) (n:=12) (by decide : ((List.range' 180 12).all check10)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block10_192 : ∀ i, 192 ≤ i → i < 204 → check10 i=true := fun t => checked (i:=t) (a:=192) (n:=12) (by decide : ((List.range' 192 12).all check10)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block10_204 : ∀ i, 204 ≤ i → i < 210 → check10 i=true := fun t => checked (i:=t) (a:=204) (n:=6) (by decide : ((List.range' 204 6).all check10)=true)
set_option maxRecDepth 12000 in
theorem exists10 : ∃ c : Block 10 → Fin 42, Good c := by
  apply verified (data:=data10) (shifts:=shift10) (back:=back10) (width:=8) (b:=5) (by decide) (by decide)
  intro i hi
  exact (join (join (join (join block10_0 block10_12) (join block10_24 block10_36)) (join (join block10_48 block10_60) (join block10_72 (join block10_84 block10_96)))) (join (join (join block10_108 block10_120) (join block10_132 block10_144)) (join (join block10_156 block10_168) (join block10_180 (join block10_192 block10_204))))) i (Nat.zero_le _) hi

private def data13 : ℕ := 0xc7408643cba6a9547652a871b850b973c982b4219610a320c531cb637532ba95984365419760ca74a862b871a310c850c921b420ba526421a98487325430c865b9639751a760c920cb74b810ca31a941531098737621c432b754a8528640c965cb81ba63ca70b9209830c42087626510b321a6439741c753b854ba70a952cb96ca81c872cb317651c540a21095328630b642a743ca969841ba85b970b761ba206540cb43c9108421c752a5319632b9858730a974ca86a650ca91c543ba32cb807310b64194208521a874c7629863b975c954b980b432a921cba7c620a530c83174109763b6518752a864b843ca87a3219810ba96cb51c942b720c6308652a54076419753a732b9769210c870a985ba40b831ca61cb527541c943653086429621a865c810cb769874ca93a720b950ba416430b832c542753185109754cb70ba658763b982c961ca84a930c532a721b4316420cb90b543ca73ba869832a95187509764c652b7216310a420c841cba8a432b962a97587219840c7648653b541a610c520c931b730ba979321a85198647610c873b6537542a430c950cb41b820ca62a986821097408753c650b762a5426431c932cb84ba30ca71b9519875c710c8637642cb54a65194315320b821ba73ca92b960a8408764cb60b7526531ba4395408320c421a710a962b981ca85c9737653cba5a6415420a932c843c721b310c9609851a870b974b8626542ba949530c4319821b732b610ca20cb858740c976a863a7515431a983c842b3208710a621ca50cb91ba74c763b8659752964043209872b731ca21c7609510cb94ba80a963b652a7548641c853c3218761a620b910cb65c840ba83ca979852a54196437530b742b2107650c951ca80ba54cb73a972b986874194308532c642a631ca10c654b840cb97a943ba629861a8757630c8327421b5319520ca90a543cb64a87697429651b750b983c852ba2184106320c731cb989432ba53976586318540ca64a872b741a910c730c521b620ba878321a94286547520c743b9539761a630c980cb62b410ca51a976721098317543c641b632a8428650c952cb87ba51ca30b9409865c61087206432b530a5219731c754b841ba76a940cb92ca838754cb50c7615321ca4294108620b643a730a965c983ba81b9727643cba4b6504210b931c830c751a532c9629854b872a970a8616532ba93ca54c310a820cb72b6409421b8518743a761c98697505421a982b943cb20c971ba61ca538310a74076329650b875c86443109871a832cba1b860a950b942c720c9636521c854a764b753c32087609721ba90ca75c984a831cb61b8525410b7439653a642cb21c7658610ca98b964b8739720ba50a741c430a63285429531ba10b654c750b987a853a762c861ca949630cb32952174318420c6409543cba9b8749862b631a830a765c732a4219710b520c851cb538432ba98a7638751a520c9729654b6219310c860ca41b740ba427321a98796527640c941b8618543a510c820cb75b930ca63a931621098768541c653b830a7507432c940cb71ba64ca82b9529820c51087657430b542ca72c9646321cb83ba60a953b971a841c871cb407654c632a431b961b8535210ba72ca959842a8609730b760cba36543b5219320a850a742c410a961b9848731c975c862ca65ba925432a410c821c9749631cb309850a8737620b864b751b954a9814321c930b710b8638520cba2c8749762c651a753a640a84398703210cb82ca60a752c741ba91b7638651b5409642c9539732c876c210ba71cb959641b630a980a6527540ca438531b8428621b765cb10a960ba848530ca52c9879541c643b9327420a7317510a654cba0c985a973c742b941b8768430b532a821c6319620c621b510ca40cb93ba82a9719860c875b764a653954284317320c541b430ca32b921a810c970cb86ba75a9649853874276316520c530cb42ba31a920c981b870ca76b965a8549743863275216410
private def shift13 : ℕ := 0x2ca000000000000000000000000000000000000000000000000000000000000000000000000000002c900000000000000000000000000000000000002c8000000000000000002c700000002c6002c5b124a000000000000000000000000000000000000000000000000000000000000000000000000000002c300000000000000000000000000000000000002c2000000000000000002c100000002c0002bfafa4600000000000000000000000000000000000002bd000000000000000002bc00000002bb002baae642000000000000000002b800000002b7002b6ad63e00000002b4002b3aca3a002b1ac236abe328ba28000000000000000000000000000000000000000000000000000000000000000000000000000002ae00000000000000000000000000000000000002ad000000000000000002ac00000002ab002aaaa62800000000000000000000000000000000000002a8000000000000000002a700000002a6002a5a9224000000000000000002a300000002a2002a1a8220000000029f0029ea761c0029ca6e18a6a148420a000000000000000000000000000000000000029900000000000000000298000000029700296a560a00000000000000000294000000029300292a460600000002900028fa3a020028da31fea2dfa7d9f00000000000000000028a000000028900288a1df0000000028600285a11ec00283a09e8a05e4781da00000002800027f9f9da0027d9f1d69edd2739c80027a9e5c89e1c4701ba9ddba6d9b06c1aa69a6f000000000000000000000000000000000000000000000000000000000000000000000000000002750000000000000000000000000000000000000274000000000000000002730000000272002719c1a6000000000000000000000000000000000000026f0000000000000000026e000000026d0026c9ada20000000000000000026a00000002690026899d9e0000000266002659919a0026398996985926398800000000000000000000000000000000000002600000000000000000025f000000025e0025d971880000000000000000025b000000025a0025996184000000025700256955800025494d7c949785d16e0000000000000000025100000002500024f9356e0000000249002459056a0023d8e5668d5625795800000002310022788d580021f86d5485d50531460021382546815424f938805384d12e4b928491f600000000000000000000000000000000000001f9000000000000000001ef00000001eb001e778d24000000000000000001d900000001d5001d171d2000000001c3001b96b91c001a568518675144410a0000000000000000019900000001950019161d0a00000001830017f5ed06001775b5025a4fe3e8f400000001650016155cf40015353cf0514ec3a0e2001414dce24b0de368d448cd4340ca328c4301180000000000000000011b000000011700113424c00000000105001013f4bc000f33bcb83acb42c0aa00000000e1000dd34caa000c82fca62eca227898000b72cc982a4942408a2948a218802007a1d89a000000009700093224760007e1d4721c46e1a8640006d18c6417c6017056154561484c1304610843000410f4420cc3e0e8340a0340c02a0a824080180002007016058100300d00008010090000500400
private def back13 : ℕ := 0xa67b637a85ab4085951204990cb5fc204841065dca1b2ba2127f83e1d53e967089b9496886a5917957ae22d925aeaa51100d74a41f81353e208f438cc52eceb2c9734199513c486b6741b8d48ec27b00ce0703876e84375c43497969d6a79d8945a684ca061f4b9918cd265e08aa94678f54ddf795cbe86d1403d8a6f6ad1de72841426d55b8364c1454ab263c6869c00967a0c404c4e72b8de29439598d92cd126218b7e83010a73910f10ec78ab92d99d716e2c21862943c088b9d619955306611196b399bc302475447606e638446f0adc89c5d49dec30bcbc3412b6310c5b890084145767d47d826629b81c054b895768e5044fb426aa691227e61275e28850891e5cb231e20f68ba026294467b1c4e74d5824549b189ca3190a1dee871fe646343f8492163eaed0e6064f4a8fd570b07a82da8ca0929454e9a6355f27143673e092c5262a06441caa898238dab24701697ea703a970253978e781cd9c589b29b97d14e215e04c3cc2c5d41fa81055f85f1a8cc99a0280ce41ae89539205908e802b5b16458fc0772548952ab579af8e90411069959ebaf0626ec758bdc7ad8d6650af478b8004ff20c139c0f987a8e011a056888361700cceea74c328515816b3346c41f1be755ce9fa55169b72604152e155ed3c23d9a0d583785f189d7c0f2314065b96a423c1252d0a3324934e070665e50a4ac069fc464572763908aa50569aa2a6a4b26b63ce86943f3220e5401e3e1b0978522fe651fdf535d3571a7c44da8ae481aa2380193d4ee9e68a8f9e8f717276475de15524774686e8da8f572288ab3c959048eca042e3e9931ec5403563386caa4cb6422a6adcc76c5c19216c505aa0d1617ce084bd8d87dcd79218890fc8ca4e8d518259ec218637609f7beaf12a2ca6184a34db0c8a488a0107619001a31145d252587a1f65b5289bd9b1d0378ad30a458785e823a94d29e69744cfb211716d765948b2794c37c281c8ca61a4d6e44755abd2a426a64ba6d25dab15f675547ed43601c082cef9051042ddf15a6d24a205de30740977d0193b60c65a864d05092de946e256382a48ebe7997a9d40ca8940970c2429605a47e4fe0a21cc42f6400e89aac0252b650549d251d366ce9f38a6084dc319623228e06b0187fe7910dd9772c131a9540eb18580b4cc7a2d5531c5fd2dd278cc8d0919f90e9294cf64a5b6afcd305d1a9b1ccad288a90800286d518607c0e96a5005bd0d6fc319ec3e6144b37192a1458
private def check13 := check 13 13 data13 shift13 back13 10
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_0 : ∀ i, 0 ≤ i → i < 12 → check13 i=true := fun t => checked (i:=t) (a:=0) (n:=12) (by decide : ((List.range' 0 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_12 : ∀ i, 12 ≤ i → i < 24 → check13 i=true := fun t => checked (i:=t) (a:=12) (n:=12) (by decide : ((List.range' 12 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_24 : ∀ i, 24 ≤ i → i < 36 → check13 i=true := fun t => checked (i:=t) (a:=24) (n:=12) (by decide : ((List.range' 24 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_36 : ∀ i, 36 ≤ i → i < 48 → check13 i=true := fun t => checked (i:=t) (a:=36) (n:=12) (by decide : ((List.range' 36 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_48 : ∀ i, 48 ≤ i → i < 60 → check13 i=true := fun t => checked (i:=t) (a:=48) (n:=12) (by decide : ((List.range' 48 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_60 : ∀ i, 60 ≤ i → i < 72 → check13 i=true := fun t => checked (i:=t) (a:=60) (n:=12) (by decide : ((List.range' 60 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_72 : ∀ i, 72 ≤ i → i < 84 → check13 i=true := fun t => checked (i:=t) (a:=72) (n:=12) (by decide : ((List.range' 72 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_84 : ∀ i, 84 ≤ i → i < 96 → check13 i=true := fun t => checked (i:=t) (a:=84) (n:=12) (by decide : ((List.range' 84 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_96 : ∀ i, 96 ≤ i → i < 108 → check13 i=true := fun t => checked (i:=t) (a:=96) (n:=12) (by decide : ((List.range' 96 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_108 : ∀ i, 108 ≤ i → i < 120 → check13 i=true := fun t => checked (i:=t) (a:=108) (n:=12) (by decide : ((List.range' 108 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_120 : ∀ i, 120 ≤ i → i < 132 → check13 i=true := fun t => checked (i:=t) (a:=120) (n:=12) (by decide : ((List.range' 120 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_132 : ∀ i, 132 ≤ i → i < 144 → check13 i=true := fun t => checked (i:=t) (a:=132) (n:=12) (by decide : ((List.range' 132 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_144 : ∀ i, 144 ≤ i → i < 156 → check13 i=true := fun t => checked (i:=t) (a:=144) (n:=12) (by decide : ((List.range' 144 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_156 : ∀ i, 156 ≤ i → i < 168 → check13 i=true := fun t => checked (i:=t) (a:=156) (n:=12) (by decide : ((List.range' 156 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_168 : ∀ i, 168 ≤ i → i < 180 → check13 i=true := fun t => checked (i:=t) (a:=168) (n:=12) (by decide : ((List.range' 168 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_180 : ∀ i, 180 ≤ i → i < 192 → check13 i=true := fun t => checked (i:=t) (a:=180) (n:=12) (by decide : ((List.range' 180 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_192 : ∀ i, 192 ≤ i → i < 204 → check13 i=true := fun t => checked (i:=t) (a:=192) (n:=12) (by decide : ((List.range' 192 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_204 : ∀ i, 204 ≤ i → i < 216 → check13 i=true := fun t => checked (i:=t) (a:=204) (n:=12) (by decide : ((List.range' 204 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_216 : ∀ i, 216 ≤ i → i < 228 → check13 i=true := fun t => checked (i:=t) (a:=216) (n:=12) (by decide : ((List.range' 216 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_228 : ∀ i, 228 ≤ i → i < 240 → check13 i=true := fun t => checked (i:=t) (a:=228) (n:=12) (by decide : ((List.range' 228 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_240 : ∀ i, 240 ≤ i → i < 252 → check13 i=true := fun t => checked (i:=t) (a:=240) (n:=12) (by decide : ((List.range' 240 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_252 : ∀ i, 252 ≤ i → i < 264 → check13 i=true := fun t => checked (i:=t) (a:=252) (n:=12) (by decide : ((List.range' 252 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_264 : ∀ i, 264 ≤ i → i < 276 → check13 i=true := fun t => checked (i:=t) (a:=264) (n:=12) (by decide : ((List.range' 264 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_276 : ∀ i, 276 ≤ i → i < 288 → check13 i=true := fun t => checked (i:=t) (a:=276) (n:=12) (by decide : ((List.range' 276 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_288 : ∀ i, 288 ≤ i → i < 300 → check13 i=true := fun t => checked (i:=t) (a:=288) (n:=12) (by decide : ((List.range' 288 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_300 : ∀ i, 300 ≤ i → i < 312 → check13 i=true := fun t => checked (i:=t) (a:=300) (n:=12) (by decide : ((List.range' 300 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_312 : ∀ i, 312 ≤ i → i < 324 → check13 i=true := fun t => checked (i:=t) (a:=312) (n:=12) (by decide : ((List.range' 312 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_324 : ∀ i, 324 ≤ i → i < 336 → check13 i=true := fun t => checked (i:=t) (a:=324) (n:=12) (by decide : ((List.range' 324 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_336 : ∀ i, 336 ≤ i → i < 348 → check13 i=true := fun t => checked (i:=t) (a:=336) (n:=12) (by decide : ((List.range' 336 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_348 : ∀ i, 348 ≤ i → i < 360 → check13 i=true := fun t => checked (i:=t) (a:=348) (n:=12) (by decide : ((List.range' 348 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_360 : ∀ i, 360 ≤ i → i < 372 → check13 i=true := fun t => checked (i:=t) (a:=360) (n:=12) (by decide : ((List.range' 360 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_372 : ∀ i, 372 ≤ i → i < 384 → check13 i=true := fun t => checked (i:=t) (a:=372) (n:=12) (by decide : ((List.range' 372 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_384 : ∀ i, 384 ≤ i → i < 396 → check13 i=true := fun t => checked (i:=t) (a:=384) (n:=12) (by decide : ((List.range' 384 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_396 : ∀ i, 396 ≤ i → i < 408 → check13 i=true := fun t => checked (i:=t) (a:=396) (n:=12) (by decide : ((List.range' 396 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_408 : ∀ i, 408 ≤ i → i < 420 → check13 i=true := fun t => checked (i:=t) (a:=408) (n:=12) (by decide : ((List.range' 408 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_420 : ∀ i, 420 ≤ i → i < 432 → check13 i=true := fun t => checked (i:=t) (a:=420) (n:=12) (by decide : ((List.range' 420 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_432 : ∀ i, 432 ≤ i → i < 444 → check13 i=true := fun t => checked (i:=t) (a:=432) (n:=12) (by decide : ((List.range' 432 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_444 : ∀ i, 444 ≤ i → i < 456 → check13 i=true := fun t => checked (i:=t) (a:=444) (n:=12) (by decide : ((List.range' 444 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_456 : ∀ i, 456 ≤ i → i < 468 → check13 i=true := fun t => checked (i:=t) (a:=456) (n:=12) (by decide : ((List.range' 456 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_468 : ∀ i, 468 ≤ i → i < 480 → check13 i=true := fun t => checked (i:=t) (a:=468) (n:=12) (by decide : ((List.range' 468 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_480 : ∀ i, 480 ≤ i → i < 492 → check13 i=true := fun t => checked (i:=t) (a:=480) (n:=12) (by decide : ((List.range' 480 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_492 : ∀ i, 492 ≤ i → i < 504 → check13 i=true := fun t => checked (i:=t) (a:=492) (n:=12) (by decide : ((List.range' 492 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_504 : ∀ i, 504 ≤ i → i < 516 → check13 i=true := fun t => checked (i:=t) (a:=504) (n:=12) (by decide : ((List.range' 504 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_516 : ∀ i, 516 ≤ i → i < 528 → check13 i=true := fun t => checked (i:=t) (a:=516) (n:=12) (by decide : ((List.range' 516 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_528 : ∀ i, 528 ≤ i → i < 540 → check13 i=true := fun t => checked (i:=t) (a:=528) (n:=12) (by decide : ((List.range' 528 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_540 : ∀ i, 540 ≤ i → i < 552 → check13 i=true := fun t => checked (i:=t) (a:=540) (n:=12) (by decide : ((List.range' 540 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_552 : ∀ i, 552 ≤ i → i < 564 → check13 i=true := fun t => checked (i:=t) (a:=552) (n:=12) (by decide : ((List.range' 552 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_564 : ∀ i, 564 ≤ i → i < 576 → check13 i=true := fun t => checked (i:=t) (a:=564) (n:=12) (by decide : ((List.range' 564 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_576 : ∀ i, 576 ≤ i → i < 588 → check13 i=true := fun t => checked (i:=t) (a:=576) (n:=12) (by decide : ((List.range' 576 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_588 : ∀ i, 588 ≤ i → i < 600 → check13 i=true := fun t => checked (i:=t) (a:=588) (n:=12) (by decide : ((List.range' 588 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_600 : ∀ i, 600 ≤ i → i < 612 → check13 i=true := fun t => checked (i:=t) (a:=600) (n:=12) (by decide : ((List.range' 600 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_612 : ∀ i, 612 ≤ i → i < 624 → check13 i=true := fun t => checked (i:=t) (a:=612) (n:=12) (by decide : ((List.range' 612 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_624 : ∀ i, 624 ≤ i → i < 636 → check13 i=true := fun t => checked (i:=t) (a:=624) (n:=12) (by decide : ((List.range' 624 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_636 : ∀ i, 636 ≤ i → i < 648 → check13 i=true := fun t => checked (i:=t) (a:=636) (n:=12) (by decide : ((List.range' 636 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_648 : ∀ i, 648 ≤ i → i < 660 → check13 i=true := fun t => checked (i:=t) (a:=648) (n:=12) (by decide : ((List.range' 648 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_660 : ∀ i, 660 ≤ i → i < 672 → check13 i=true := fun t => checked (i:=t) (a:=660) (n:=12) (by decide : ((List.range' 660 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_672 : ∀ i, 672 ≤ i → i < 684 → check13 i=true := fun t => checked (i:=t) (a:=672) (n:=12) (by decide : ((List.range' 672 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_684 : ∀ i, 684 ≤ i → i < 696 → check13 i=true := fun t => checked (i:=t) (a:=684) (n:=12) (by decide : ((List.range' 684 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_696 : ∀ i, 696 ≤ i → i < 708 → check13 i=true := fun t => checked (i:=t) (a:=696) (n:=12) (by decide : ((List.range' 696 12).all check13)=true)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem block13_708 : ∀ i, 708 ≤ i → i < 715 → check13 i=true := fun t => checked (i:=t) (a:=708) (n:=7) (by decide : ((List.range' 708 7).all check13)=true)
set_option maxRecDepth 12000 in
theorem exists13 : ∃ c : Block 13 → Fin 55, Good c := by
  apply verified (data:=data13) (shifts:=shift13) (back:=back13) (width:=10) (b:=13) (by decide) (by decide)
  intro i hi
  exact (join (join (join (join (join block13_0 (join block13_12 block13_24)) (join (join block13_36 block13_48) (join block13_60 block13_72))) (join (join (join block13_84 block13_96) (join block13_108 block13_120)) (join (join block13_132 block13_144) (join block13_156 block13_168)))) (join (join (join block13_180 (join block13_192 block13_204)) (join (join block13_216 block13_228) (join block13_240 block13_252))) (join (join (join block13_264 block13_276) (join block13_288 block13_300)) (join (join block13_312 block13_324) (join block13_336 block13_348))))) (join (join (join (join block13_360 (join block13_372 block13_384)) (join (join block13_396 block13_408) (join block13_420 block13_432))) (join (join (join block13_444 block13_456) (join block13_468 block13_480)) (join (join block13_492 block13_504) (join block13_516 block13_528)))) (join (join (join block13_540 (join block13_552 block13_564)) (join (join block13_576 block13_588) (join block13_600 block13_612))) (join (join (join block13_624 block13_636) (join block13_648 block13_660)) (join (join block13_672 block13_684) (join block13_696 block13_708)))))) i (Nat.zero_le _) hi

end QuadCert


namespace QuadColoring

theorem finite_values : Minimum 10 42 ∧ Minimum 11 55 ∧ Minimum 12 55 ∧ Minimum 13 55 := by
  have h10 : Feasible 10 42 := QuadCert.exists10
  have h13 : Feasible 13 55 := QuadCert.exists13
  refine ⟨⟨h10,fun m ⟨c,h⟩ => lower_ten c h⟩,⟨restrict_feasible (by decide : 11≤13) h13,
    fun m ⟨c,h⟩ => lower_eleven c h⟩,⟨restrict_feasible (by decide : 12≤13) h13,?_⟩,
    ⟨h13,fun m ⟨c,h⟩ => lower (by decide) c h⟩⟩
  intro m hm
  obtain ⟨c,h⟩ := hm
  have H := (coloring_residue_bounds (by decide : 4≤12) c h).1 (by decide)
  omega

theorem mathon_transfer (h : LargeAt 16) : Minimum 15 91 ∧ Minimum 16 91 :=
  ⟨successor_exact (by decide) (by decide) h,exact_of_large (by decide) h⟩

end QuadColoring

end OMA.S_mo_363198

open OMA.S_mo_363198 OMA.S_mo_363198.QuadColoring

theorem OMA.solution : type_of% @OMA.S_mo_363198.main := by
  exact ⟨finite_values, coloring_packing_bound, coloring_residue_bounds,
    fun hn c => ⟨equality_iff hn c,equality_admissible hn c⟩, keevash_transfer, mathon_transfer⟩
