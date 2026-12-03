import GraphProof

namespace BondGamma
open Finset Polynomial
open scoped BigOperators

section Choice
variable {V : Type*} [DecidableEq V]

theorem conn_add_point (E : Edges V) (A : Finset V) (v u : V) (hu : u ∈ A)
    (hc : ConnectedOn E A) (edge : (v,u) ∈ E ∨ (u,v) ∈ E) :
    ConnectedOn E (insert v A) := by
  refine ⟨⟨v,mem_insert_self ..⟩,?_⟩
  intro Y Z nY nZ hUZ hdis
  by_contra hn
  have hA : A ⊆ Y∪Z := hUZ ▸ subset_insert .. 
  have cross : (v ∈ Y ∧ u ∈ Z) ∨ (v ∈ Z ∧ u ∈ Y) := by
    rcases conn_one_side hc hA hdis hn with h | h
    · obtain ⟨z,hz⟩ := nZ
      have hzIn : z ∈ insert v A := hUZ ▸ mem_union_right Y hz
      rcases mem_insert.mp hzIn with rfl | hzA
      · exact Or.inr ⟨hz,h hu⟩
      · exact (disjoint_left.mp hdis (h hzA) hz).elim
    · obtain ⟨y,hy⟩ := nY
      have hyIn : y ∈ insert v A := hUZ ▸ mem_union_left Z hy
      rcases mem_insert.mp hyIn with rfl | hyA
      · exact Or.inl ⟨hy,h hu⟩
      · exact (disjoint_left.mp hdis hy (h hyA)).elim
  rcases edge with he | he
  · exact hn ⟨_,he,cross⟩
  · exact hn ⟨_,he,cross.elim (fun h => Or.inr ⟨h.2,h.1⟩) (fun h => Or.inl ⟨h.2,h.1⟩)⟩

/-- Choose an edge at a non-cut vertex. If deleting this edge disconnects S,
every resulting bipartition has a singleton side. This also works without
choosing a spanning tree in the formal proof. -/
theorem good_edge (E : Edges V) (S : Finset V) (hc : ConnectedOn E S) (hn : 1 < S.card) :
    ∃ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S ∧
      ∀ C D, C.Nonempty → D.Nonempty → C ∪ D = S → Disjoint C D →
        ¬Joined (E.erase e) C D → C.card = 1 ∨ D.card = 1 := by
  classical
  let candidates := S.powerset.filter (fun A => A ⊂ S ∧ ConnectedOn E A)
  obtain ⟨u,hu⟩ := hc.1
  have strict : ({u} : Finset V) ⊂ S := Finset.ssubset_iff_subset_ne.mpr
    ⟨singleton_subset_iff.mpr hu,fun eq => by simp [←eq] at hn⟩
  have nc : candidates.Nonempty := ⟨{u},mem_filter.mpr
    ⟨mem_powerset.mpr strict.le,strict,conn_single E u⟩⟩
  obtain ⟨A,hA,maximal⟩ := exists_max_image candidates Finset.card nc
  obtain ⟨hAS,hcA⟩ := (mem_filter.mp hA).2
  have N : (S \ A).Nonempty := sdiff_nonempty.mpr (Finset.ssubset_def.mp hAS).2
  have hun : A ∪ (S \ A) = S := (union_comm ..).trans (sdiff_union_of_subset hAS.le)
  obtain ⟨e,he,heCross⟩ := hc.2 A (S\A) hcA.1 N hun disjoint_sdiff
  have extend (v u : V) (hv : v ∈ S\A) (hu' : u ∈ A) (edge : (v,u) ∈ E ∨ (u,v) ∈ E) :
      (S \ A).card = 1 := by
    have hVA : insert v A ⊆ S := insert_subset_iff.mpr ⟨(mem_sdiff.mp hv).1,hAS.le⟩
    have eq : insert v A = S := by
      by_contra neq
      have mem : insert v A ∈ candidates := mem_filter.mpr
        ⟨mem_powerset.mpr hVA,Finset.ssubset_iff_subset_ne.mpr ⟨hVA,neq⟩,
         conn_add_point E A v u hu' hcA edge⟩
      have upper := maximal _ mem
      rw [card_insert_of_notMem (mem_sdiff.mp hv).2] at upper
      omega
    have hcount := card_sdiff_add_card_eq_card hAS.le
    have hsize := congrArg Finset.card eq
    rw [card_insert_of_notMem (mem_sdiff.mp hv).2] at hsize
    omega
  have oneRest : (S\A).card = 1 := heCross.elim
    (fun h => extend e.2 e.1 h.2 h.1 (Or.inr he))
    (fun h => extend e.1 e.2 h.1 h.2 (Or.inl he))
  have keep : ConnectedOn (E.erase e) A := by
    refine ⟨hcA.1,?_⟩
    intro Y Z hY hZ hU hd
    obtain ⟨p,hp,hcross⟩ := hcA.2 _ _ hY hZ hU hd
    have ep : p ≠ e := by
      rintro rfl
      have pA : p.1 ∈ A ∧ p.2 ∈ A := by
        have yA : Y ⊆ A := hU ▸ subset_union_left
        have zA : Z ⊆ A := hU ▸ subset_union_right
        exact hcross.elim (fun h => ⟨yA h.1,zA h.2⟩) (fun h => ⟨zA h.1,yA h.2⟩)
      exact heCross.elim (fun h => (mem_sdiff.mp h.2).2 pA.2) (fun h => (mem_sdiff.mp h.1).2 pA.1)
    exact ⟨p,mem_erase.mpr ⟨ep,hp⟩,hcross⟩
  have ends : e.1 ∈ S ∧ e.2 ∈ S := heCross.elim
    (fun h => ⟨hAS.le h.1,(mem_sdiff.mp h.2).1⟩) (fun h => ⟨(mem_sdiff.mp h.1).1,hAS.le h.2⟩)
  refine ⟨e,he,ends.1,ends.2,?_⟩
  intro C D nC nD hu hd hj
  have force (Y Z : Finset V) (nZ : Z.Nonempty) (hu : Y ∪ Z = S) (hd : Disjoint Y Z)
      (h : A ⊆ Y) : Z.card = 1 := by
    have hz : Z ⊆ S\A := fun x hx => mem_sdiff.mpr ⟨hu ▸ mem_union_right Y hx,
      fun hh => disjoint_left.mp hd (h hh) hx⟩
    have le := card_le_card hz
    have pos := card_pos.mpr nZ
    omega
  rcases conn_one_side keep (hu ▸ hAS.le) hd hj with h | h
  · exact Or.inr (force C D nD hu hd h)
  · exact Or.inl (force D C nC ((union_comm ..).trans hu) hd.symm h)

end Choice

section Signed
variable {V : Type*} [Fintype V] [DecidableEq V]
noncomputable def sign (S : Finset V) : P := (-1)^(S.card-1)
noncomputable def signedF (F : Edges V → Finset V → P) (E : Edges V) (S : Finset V) :=
  sign S * F E S
noncomputable def aux (F : Edges V → Finset V → P) (E : Edges V) (S : Finset V) :=
  sign S * moment (F E) 1 S

omit [Fintype V] in
theorem sign_shrink {v : V} (T S : RootSets v) (h : T ≤ S) :
    sign S.val = sign T.val * sign (shrink T S).val := by
  have hsum := card_shrink h
  have p := card_pos.mpr (show T.val.Nonempty from ⟨v,T.property⟩)
  have q := card_pos.mpr (show (shrink T S).val.Nonempty from ⟨v,(shrink T S).property⟩)
  unfold sign
  rw [← pow_add]
  congr 1
  omega

omit [Fintype V] in
theorem sign_two (A B : Finset V) (hA : A.Nonempty) (hB : B.Nonempty) (hd : Disjoint A B) :
    sign (A∪B) = -(sign A * sign B) := by
  have ea : (A∪B).card-1 = (A.card-1)+(B.card-1)+1 := by
    have := card_pos.mpr hA; have := card_pos.mpr hB
    rw [card_union_of_disjoint hd]; omega
  simp [sign,ea,pow_add]

noncomputable def attachFactor (m n : ℕ) : P :=
  if m=1 ∧ n=1 then 1+X else if m=1 ∨ n=1 then 1 else 0

theorem aux_singleton {F : Edges V → Finset V → P} (law : SourceLaw F) (E : Edges V) (v : V) :
    aux F E {v} = 1 := by simp [aux,sign,moment_singleton,law.singleton]

theorem eval_connected {F : Edges V → Finset V → P} (law : SourceLaw F)
    (E : Edges V) (A : Finset V) (hc : ConnectedOn E A) :
    moment (F E) X A = (if A.card=1 then X else 1)*moment (F E) 1 A := by
  by_cases hn : A.card = 1
  · obtain ⟨u,hu⟩ := card_eq_one.mp hn
    simp [hu,moment_singleton,law.singleton]
  · have := card_pos.mpr hc.1
    simp [hn,law.eval E A hc (by omega)]

/-- The three rows of the weight table in PROOF.md, in a single identity.
The sign-corrected singleton auxiliary is one. -/
theorem weight_two {F : Edges V → Finset V → P} (law : SourceLaw F)
    (H : Edges V) (v b : V) (T : RootSets v) (A B : Finset V)
    (hT : ConnectedOn (insert (v,b) H) T.val) (hOld : ¬ConnectedOn H T.val)
    (hu : A∪B=T.val) (ca : ConnectedOn H A) (cb : ConnectedOn H B)
    (hd : Disjoint A B) (hj : ¬Joined H A B) :
    sign T.val * coeffTube H v b F T = aux F H A * aux F H B * attachFactor A.card B.card := by
  classical
  have raw : -divided (F H) T.val =
      -(moment (F H) 1 A * moment (F H) 1 B) * attachFactor A.card B.card := by
    apply mul_right_cancel₀ x_sub_one
    rw [neg_mul,divided_spec,←hu,law.factor H A B hd hj,law.factor H A B hd hj,
        eval_connected law H A ca,eval_connected law H B cb]
    by_cases ha : A.card=1 <;> by_cases hb : B.card=1 <;> simp [attachFactor,ha,hb] <;> ring
  rw [coeffTube,ite_eq_left ⟨hT,hOld⟩,raw,←hu,sign_two A B ca.1 cb.1 hd]
  unfold aux
  ring

def auxRank (S : Finset V) := if S.card=1 then 0 else S.card

def Positive (F : Edges V → Finset V → P) (E : Edges V) (S : Finset V) : Prop :=
  Gamma (S.card-1) (signedF F E S) ∧ Gamma (auxRank S) (aux F E S)

noncomputable def weight (F : Edges V → Finset V → P) (H : Edges V) (v b : V) (T : RootSets v) :=
  sign T.val * coeffTube H v b F T

noncomputable def term (val : (Edges V → Finset V → P) → Edges V → Finset V → P)
    (F : Edges V → Finset V → P) (H : Edges V) (v b : V) (S T : RootSets v) : P :=
  if T ≤ S then weight F H v b T *
      val F (mapEdges (collapse v T.val) (insert (v,b) H)) (shrink T S).val else 0

theorem signed_expansion {F : Edges V → Finset V → P} (law : SourceLaw F)
    (H : Edges V) (v b : V) (S : RootSets v) :
    signedF F (insert (v,b) H) S.val = signedF F H S.val + ∑ T, term signedF F H v b S T := by
  classical
  rw [signedF,(graph_deletion law H v b).1 S,mul_add,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro T _
  by_cases ht : T ≤ S
  · simp only [term,ht,ite_true,weight,signedF,contractRow,quotientValue,sign_shrink T S ht]
    ring
  · simp [term,contractRow,ht]

theorem aux_expansion {F : Edges V → Finset V → P} (law : SourceLaw F)
    (H : Edges V) (v b : V) (S : RootSets v) :
    aux F (insert (v,b) H) S.val =
      (aux F H S.val + weight F H v b S) +
      ∑ T ∈ (univ.erase S), term aux F H v b S T := by
  classical
  have all : aux F (insert (v,b) H) S.val =
      aux F H S.val + ∑ T, term aux F H v b S T := by
    rw [aux,(graph_deletion law H v b).2 1 S,mul_add,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro T _
    by_cases ht : T ≤ S
    · simp only [term,ht,ite_true,weight,aux,quotientValue,sign_shrink T S ht]
      ring
    · simp [term,ht]
  rw [all, ←Finset.sum_erase_add (univ : Finset (RootSets v)) _ (mem_univ S)]
  have diag : term aux F H v b S S = weight F H v b S := by
    simp [term,shrink,aux_singleton law]
  rw [diag]; ring

theorem weight_positive {F : Edges V → Finset V → P} (law : SourceLaw F)
    (H : Edges V) (v b : V) (T : RootSets v) (n : ℕ) (hsize : T.val.card ≤ n)
    (smaller : ∀ E C, C.card < n → ConnectedOn E C → Positive F E C) :
    Gamma (T.val.card-1) (weight F H v b T) := by
  classical
  by_cases ha : coeffTube H v b F T = 0
  · simpa [weight,ha] using Gamma.zero (T.val.card-1)
  obtain ⟨ht,hOld⟩ := nonzero_tube H v b F T ha
  obtain ⟨A,B,hu,_,_,hd,hj,ca,cb⟩ := newly_connected ht hOld
  have c : A.card+B.card=T.val.card := (card_union_of_disjoint hd).symm.trans (congrArg Finset.card hu)
  have pA := card_pos.mpr ca.1; have pB := card_pos.mpr cb.1
  have gA := (smaller H A (by omega) ca).2
  have gB := (smaller H B (by omega) cb).2
  unfold weight
  rw [weight_two law H v b T A B ht hOld hu ca cb hd hj]
  by_cases hA : A.card=1 <;> by_cases hB : B.card=1
  · simp only [auxRank,hA,hB,ite_true] at gA gB
    simp [attachFactor,hA,hB]
    convert (gA.mul gB).mul Gamma.onePlus using 1
    omega
  · simp only [auxRank,hA,hB,ite_true,ite_false] at gA gB
    simp [attachFactor,hA,hB]
    convert gA.mul gB using 1
    omega
  · simp only [auxRank,hA,hB,ite_true,ite_false] at gA gB
    simp [attachFactor,hA,hB]
    convert gA.mul gB using 1
    omega
  · simpa [attachFactor,hA,hB] using Gamma.zero (T.val.card-1)

theorem term_positive {F : Edges V → Finset V → P} (law : SourceLaw F)
    (H : Edges V) (v b : V) (S T : RootSets v) (hc : ConnectedOn (insert (v,b) H) S.val)
    (smaller : ∀ E C, C.card < S.val.card → ConnectedOn E C → Positive F E C) :
    Gamma (S.val.card-1) (term signedF F H v b S T) ∧
    (T ≠ S → Gamma S.val.card (term aux F H v b S T)) := by
  classical
  by_cases ht : T ≤ S
  · by_cases ha : coeffTube H v b F T = 0
    · simp only [term,ht,ite_true,weight,ha,mul_zero,zero_mul]
      exact ⟨Gamma.zero _,fun _ => Gamma.zero _⟩
    obtain ⟨cT,nT⟩ := nonzero_tube H v b F T ha
    have nt : 1 < T.val.card := by
      have := card_pos.mpr cT.1
      by_contra! h
      obtain ⟨u,hu⟩ := card_eq_one.mp (show T.val.card=1 by omega)
      exact nT (hu ▸ conn_single H u)
    have rank := card_shrink ht
    have gW := weight_positive law H v b T S.val.card (card_le_card ht) smaller
    have cg := (conn_shrink T S _ ht cT).mpr hc
    have pos := card_pos.mpr cg.1
    obtain ⟨gp,gq⟩ := smaller _ _ (by omega) cg
    simp only [term,ht,ite_true]
    refine ⟨?_,fun hne => ?_⟩
    · convert gW.mul gp using 1; omega
    · have lt : T.val.card < S.val.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨ht,fun eq => hne (Subtype.ext eq)⟩)
      have neq : (shrink T S).val.card ≠ 1 := by omega
      simp only [auxRank,neq,ite_false] at gq
      convert gW.mul gq using 1; omega
  · simp only [term,ht,ite_false]
    exact ⟨Gamma.zero _,fun _ => Gamma.zero _⟩

/-- The contribution left after isolating the full-set term in the auxiliary
sum. A singleton bridge side cancels the starting moment; with two
singletons the surviving contribution is X at rank 2. -/
theorem aux_base {F : Edges V → Finset V → P} (law : SourceLaw F)
    (H : Edges V) (v b : V) (S : RootSets v) (hG : ConnectedOn (insert (v,b) H) S.val)
    (hn : 1 < S.val.card)
    (choice : ∀ C D : Finset V, C.Nonempty → D.Nonempty → C ∪ D = S.val → Disjoint C D →
      ¬Joined H C D → C.card=1 ∨ D.card=1)
    (lower : ConnectedOn H S.val → Positive F H S.val) :
    Gamma S.val.card (aux F H S.val + weight F H v b S) := by
  classical
  by_cases hH : ConnectedOn H S.val
  · have hx := (lower hH).2
    simpa [auxRank,weight,coeffTube,hH,show S.val.card≠1 by omega] using hx
  obtain ⟨A,B,hu,_,_,hd,hj,ca,cb⟩ := newly_connected hG hH
  have eq : aux F H S.val = -(aux F H A * aux F H B) := by
    rw [aux,←hu,law.factor H A B hd hj,sign_two A B ca.1 cb.1 hd]
    unfold aux
    ring
  rw [weight,weight_two law H v b S A B hG hH hu ca cb hd hj,eq]
  have oneSide := choice A B ca.1 cb.1 hu hd hj
  by_cases ha : A.card=1 ∧ B.card=1
  · obtain ⟨u,hu'⟩ := card_eq_one.mp ha.1
    obtain ⟨w,hw'⟩ := card_eq_one.mp ha.2
    have size : S.val.card=2 := by rw [←hu,card_union_of_disjoint hd,ha.1,ha.2]
    rw [show attachFactor A.card B.card = 1+X by simp [attachFactor,ha],size,hu',hw',
      aux_singleton law,aux_singleton law]
    convert Gamma.variable using 1; ring
  · simpa [attachFactor,ha,oneSide] using Gamma.zero S.val.card

/-- Both positive polynomials for every connected finite graph. -/
theorem connected_positive {F : Edges V → Finset V → P} (law : SourceLaw F)
    (E : Edges V) (S : Finset V) (hc : ConnectedOn E S) : Positive F E S := by
  classical
  by_cases hn : 1 < S.card
  · obtain ⟨e,he,hev,_,choice⟩ := good_edge E S hc hn
    let H := E.erase e
    let s : RootSets e.1 := ⟨S,hev⟩
    have back : insert (e.1,e.2) H = E := by simpa [H] using insert_erase he
    have hG : ConnectedOn (insert (e.1,e.2) H) s.val := back ▸ hc
    have hEdges : H.card < E.card := card_lt_card (erase_ssubset he)
    have small (K : Edges V) (C : Finset V) (lt : C.card < S.card) (h : ConnectedOn K C) :
        Positive F K C := connected_positive law K C h
    have old (h : ConnectedOn H S) : Positive F H S := connected_positive law H S h
    have initial : Gamma (S.card-1) (signedF F H S) := by
      by_cases h : ConnectedOn H S
      · exact (old h).1
      · simpa [signedF,law.off H S h] using Gamma.zero (S.card-1)
    have terms (T : RootSets e.1) := term_positive law H e.1 e.2 s T hG small
    have eqP := signed_expansion law H e.1 e.2 s
    have eqQ := aux_expansion law H e.1 e.2 s
    rw [back] at eqP eqQ
    constructor
    · change Gamma (S.card-1) (signedF F E s.val)
      rw [eqP]
      exact initial.add (Gamma.finiteSum _ _ _ fun T _ => (terms T).1)
    · change Gamma (auxRank S) (aux F E s.val)
      rw [eqQ]
      simp only [auxRank,show S.card≠1 by omega,ite_false]
      refine (aux_base law H e.1 e.2 s hG hn choice old).add (Gamma.finiteSum _ _ _ ?_)
      intro T ht
      exact (terms T).2 (mem_erase.mp ht).1
  · have h := card_pos.mpr hc.1
    obtain ⟨v,rfl⟩ := card_eq_one.mp (show S.card=1 by omega)
    simpa [Positive,signedF,sign,auxRank,law.singleton,aux_singleton law] using
      (And.intro Gamma.one Gamma.one)
termination_by (S.card,E.card)
decreasing_by
  all_goals first | exact Prod.Lex.left _ _ (by assumption) | exact Prod.Lex.right _ (by assumption)

/-- All one-edge additions to a connected spanning graph, with endpoints
possibly outside the active vertex subset. -/
theorem one_edge_positive {F : Edges V → Finset V → P} (law : SourceLaw F)
    (H : Edges V) (v b : V) (S : Finset V) (hc : ConnectedOn H S) :
    Gamma (S.card-1) (signedF F (insert (v,b) H) S - signedF F H S) := by
  classical
  by_cases hv : v ∈ S
  · let s : RootSets v := ⟨S,hv⟩
    have cg := conn_mono (subset_insert (v,b) H) hc
    have small (K : Edges V) (C : Finset V) (_ : C.card < S.card) (h : ConnectedOn K C) :
        Positive F K C := connected_positive law K C h
    change Gamma (S.card-1) (signedF F (insert (v,b) H) s.val - signedF F H s.val)
    rw [signed_expansion law H v b s,add_sub_cancel_left]
    exact Gamma.finiteSum _ _ _ (fun T _ => (term_positive law H v b s T cg small).1)
  · have eq := law.local_eq (insert (v,b) H) H S (fun D hd => conn_off_edge H D (fun h => hv (hd h)))
    simpa [signedF,eq] using Gamma.zero (S.card-1)

/-- Recurrence (3.1) implies the full spanning-subgraph statement on every
connected component, including equality of graphs. -/
theorem connected_difference {F : Edges V → Finset V → P} (law : SourceLaw F)
    (G H : Edges V) (S : Finset V) (hHG : H ⊆ G) (hc : ConnectedOn H S) :
    Gamma (S.card-1) (signedF F G S - signedF F H S) := by
  classical
  have grow (extra : Edges V) :
      Gamma (S.card-1) (signedF F (extra∪H) S - signedF F H S) := by
    induction extra using Finset.induction_on with
    | empty => simpa using Gamma.zero (S.card-1)
    | insert e extra _ ih =>
      have h := one_edge_positive law (extra∪H) e.1 e.2 S (conn_mono subset_union_right hc)
      rw [insert_union]
      convert h.add ih using 1
      simp only [Prod.mk.eta]
      ring
  simpa [sdiff_union_of_subset hHG] using grow (G\H)

end Signed
end BondGamma
