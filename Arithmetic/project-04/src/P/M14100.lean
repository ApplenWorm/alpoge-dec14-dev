import P.M16746
import P.M69354
import P.M69660
set_option autoImplicit false

noncomputable section
namespace w258468.w194106.Y
open MvPolynomial IntermediateField Set GT
open w848704 (w687479)
open w955610 (w001567)
open w756626 (v071449 w179820 w020736 U w187501)
open w258468.Y (v795964)
open Fintype (card)
theorem w877684 (w058720 : w258468.Y.w348284) (w352420 : w258468.Y.w639525) (lw : w258468.Y.w380013) (sub : w803620.w456900) (down : w803620.w825979) (w401430 : w803620.w357598) (w455305 : w756626.w316072) (w296653 : w756626.w126738) (w641148 : w756626.w710439)
    (w712678 : w756626.w314714) : w258468.Y.w218252 := by
  intro w269440 wp
  obtain ⟨C₁, b₁, h₁⟩ := w058720 w269440 wp
  obtain ⟨C₂, b₂, h₂⟩ := w352420 w269440
  obtain ⟨C₃, b₃, h₃⟩ := lw
  obtain ⟨G₀, G₂, w915132, hg⟩ := w375114 w258468.w838288.W.w847157 b₁ b₂ b₃
  refine ⟨fun s => U 71 (w915132 s), fun s => (hg s).2.2.2, fun s K ι _ _ _ _ _ N T η cd hT w942729 dom => ?_⟩
  obtain ⟨n, hn, ξ, m, gen, W, le, w492572, gt⟩ := h₁ s K ι N T η cd hT w942729 dom
  obtain ⟨e0, e2, w033666, -⟩ := hg s
  beta_reduce
  generalize G₀ s = g₀ at e0 e2
  generalize G₂ s = g₂ at e2 w033666
  generalize w915132 s = g₄ at w033666
  have l1 := w187501 25 g₀
  have w079641 := w187501 1 (C₂ (U 25 g₀) + U 25 g₀)
  have w166225 := w187501 35 g₂
  have w285968 := w187501 71 g₄
  have w205606 : card (ι ⊕ Fin n × Fin N) ≤ s + C₁ s * s := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have := Nat.mul_le_mul hn (show N ≤ s by omega)
    omega
  have c0 : card Empty = 0 := Fintype.card_empty
  have w125023 := Fintype.card_fin (card (ι ⊕ Fin n × Fin N) + 1)
  have c1 := Fintype.card_sum (α := ι ⊕ Fin n × Fin N) (β := Fin (card (ι ⊕ Fin n × Fin N) + 1))
  obtain ⟨I, w790517⟩ : ∃ I : Ideal (MvPolynomial (ι ⊕ Fin n × Fin N) w687479),
    I = Ideal.span (rename Sum.inl '' {A ∈ w001567 w687479 η | v071449 s A} ∪ ⋃ i, rename (Sum.map id fun l => (i, l)) '' T) := ⟨_, rfl⟩
  have hI : w020736 g₀ I := w756626.w020736.v376620 w790517 (by
    rintro _ (⟨A, a, rfl⟩ | h)
    · exact (a.2.mono (by omega)).w876644 (by omega) Sum.inl_injective
    · obtain ⟨i, A, a, rfl⟩ := mem_iUnion.1 h
      exact ((hT A a).mono (by omega)).w876644 (by omega) (Sum.map_injective.2 ⟨Function.injective_id, fun _ _ e => congrArg Prod.snd e⟩))
  have ev : ∀ (M : Type) [Field M] [Algebra w687479 M] (κ : ι → M) (x : Fin n × Fin N → M) i (A : MvPolynomial (ι ⊕ Fin N) w687479),
      aeval (Sum.elim κ x) (rename (Sum.map id fun l => (i, l)) A) = aeval (Sum.elim κ fun l => x (i, l)) A := fun M _ _ κ x i A => by
    rw [aeval_rename, Sum.elim_comp_map]
    rfl
  have w456038 : ∀ (M : Type) [Field M] [Algebra w687479 M] (κ : ι → M) (x : Fin n × Fin N → M), w001567 w687479 η ≤ w001567 w687479 κ → (∀ i, (fun l => x (i, l)) ∈ v795964 T κ) →
      I ≤ w001567 w687479 (Sum.elim κ x) := fun M _ _ κ x u v => w790517.le.trans (Ideal.span_le.2 (by
    rintro _ (⟨A, a, rfl⟩ | h)
    · exact (aeval_rename _ _ A).trans (u a.1)
    · obtain ⟨i, A, a, rfl⟩ := mem_iUnion.1 h
      exact (ev M κ x i A).trans (v i A a)))
  have mp := w650654 w641148 (w456038 K η ξ le_rfl m) (fun A a => w942729.2.le (J := I.comap (rename Sum.inl : _ →ₐ[w687479] _)) (fun A a p => w790517.ge (Ideal.subset_span (.inl ⟨A, ⟨a, p⟩, rfl⟩))) a)
    fun x h => gen x fun i A a => (ev K η x i A).symm.trans (h (w790517.ge (Ideal.subset_span (.inr (mem_iUnion.2 ⟨i, A, a, rfl⟩)))))
  obtain ⟨K₀, _, _, z, i, u, w662402, top, u0⟩ := v940843 _ le w492572
  rw [← w662402] at mp
  obtain ⟨L, _, _, _, _, j, w465623, w902116⟩ := up K w401430 (K := K₀) (by
    have := fg_adjoin_of_finite (F := w687479) (finite_range z)
    rwa [top] at this)
  have ids := (w712678 K (ι ⊕ Fin n × Fin N) Empty g₀ (by omega)).2.1 I hI _ mp
  have e := Fintype.equivFin (ι ⊕ Fin n × Fin N)
  have w327204 := w803620.w852492.w451419 (F := K) sub (j.comp i) gt
  obtain ⟨a, ha, a0, hW⟩ := h₂ (U 25 g₀) K Empty _ (rename (Sum.inr ∘ e) '' {A ∈ w001567 w687479 z | v071449 (U 25 g₀) A}) Empty.elim (by omega)
    (by
      rintro _ ⟨A, a, rfl⟩
      exact a.2.w876644 (by omega) (Sum.inr_injective.comp e.injective)) L (j ∘ (z ∘ e.symm))
    (fun P => (w902116 _ _ P).trans (forall_congr' fun x => imp_congr_left ⟨fun h => by
      rintro _ ⟨A, a, rfl⟩
      have := w879837 h e
      rw [Function.comp_assoc, e.symm_comp_self] at this
      exact (aeval_rename _ _ A).trans (this a.1), fun h => by
      have := w879837 (ids.le (J := w001567 w687479 (x ∘ e)) fun A a p => (aeval_rename (Sum.inr ∘ e) (Sum.elim Empty.elim x) A).symm.trans (h _ ⟨A, ⟨a, p⟩, rfl⟩)) e.symm
      rwa [Function.comp_assoc x, e.self_comp_symm] at this⟩)) (adjoin K (range (j.comp i)))
    (by
      rw [range_comp j, e.symm.surjective.range_comp, ← w803620.w669288.w971542, top]
      exact adjoin.mono _ _ _ (range_subset_iff.2 fun a => ⟨i a, mem_top, rfl⟩)) w327204
  choose b hb w779527 using fun o => lift (g := g₂) ((ha o).1.trans (by omega)) fun α => by
    obtain ⟨P, p, r, a', r'⟩ := (ha o).2 α
    obtain ⟨c, v, e⟩ := v485831 w455305 (g := C₂ (U 25 g₀) + U 25 g₀) (by omega) (p.mono (by omega)) r r'
    exact ⟨c, v.mono e2, e⟩
  have w986238 : ∀ o, aeval (j ∘ (z ∘ e.symm)) (a o) = j (aeval z (rename e.symm (b o))) := fun o => by rw [← w779527, w201548, aeval_rename]
  have hb' : ∀ o, v071449 g₂ (rename e.symm (b o)) := fun o => (hb o).w876644 (by omega) e.symm.injective
  have w277002 : aeval z (rename e.symm (b none)) ≠ 0 := fun h => a0 (by rw [w986238, h, map_zero])
  obtain ⟨w, hw, hW'⟩ : ∃ w : Fin (card (ι ⊕ Fin n × Fin N) + 1) → K₀, (∀ l, aeval z (rename e.symm (b none)) * w l = aeval z (rename e.symm (b (some l)))) ∧
      adjoin K (range (j.comp i)) = adjoin K (range (j ∘ w)) :=
    ⟨fun l => aeval z (rename e.symm (b (some l))) / aeval z (rename e.symm (b none)), fun l => mul_div_cancel₀ _ w277002,
      hW.trans (congrArg (fun v => adjoin K (range v)) (funext fun l => by rw [w986238, w986238, Function.comp_apply, map_div₀]))⟩
  rw [hW'] at w327204
  obtain ⟨w942977, w579066⟩ := v037707 down j w465623 w w327204 u0 (hW'.le (subset_adjoin _ _ ⟨u, rfl⟩))
  obtain ⟨Q, q0, hQ, w972854⟩ := h₃ (U 35 g₂) K₀ _ w ((w712678 K₀ _ _ g₂ (by omega)).1 z w ⟨by omega, ids.mono (by omega)⟩ fun l => ⟨_, _, hb' _, hb' _, w277002, hw l⟩) w942977 w579066
  obtain ⟨P, p0, hP, w835325⟩ := fin w296653 w712678 (g := g₄) (by omega) (by omega) (hI.mono (by omega)) mp (fun o => (hb' o).mono (by omega)) w277002 hw q0 (hQ.mono (by omega))
    (w930540.w036667 (U 35 g₂)) (fun o α => (((hb' o).2 α).mono w166225).v509008) w972854
  refine ⟨n, by omega, P, hP, ⟨ξ, m, fun h => p0 (w662402.ge h)⟩, fun κ x c v => w835325 _ (fun o => SubfieldClass.ratCast_mem _ _) ?_⟩
  have := w456038 w687479 (fun i => (κ i : w687479)) (fun i => (x i : w687479)) c v
  convert this using 2
  ext o
  cases o <;> rfl
end w258468.w194106.Y
