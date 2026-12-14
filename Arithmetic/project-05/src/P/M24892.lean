module
public import P.M42101
public import P.M91697
public import P.M31339
public import P.M04861

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial

namespace w618132
open w711204

theorem w705642 {E : Type} [Field E] {g m : ℕ} (e : Fin m → Fin g → E) :
    ∃ (p : ℕ) (lam : Fin p → Fin g → E), ∀ (L : Type) [Field L] [Algebra E L] (t : Fin g → L),
      (∀ i, ∑ a, lam i a • t a = 0) ↔ t ∈ Submodule.span L (Set.range fun j a => algebraMap E L (e j a)) := by
  classical
  obtain ⟨m', e', σ, w681963, -, w477261⟩ := w671996.w131125 (Submodule.span E (Set.range e))
  refine ⟨g, fun i a => (if a = i then 1 else 0) - ∑ s, if a = σ s then e' s i else 0, fun L _ _ t => ?_⟩
  have w354342 : ∀ (t : Fin g → L) (i : Fin g),
      ∑ a, ((if a = i then 1 else 0) - ∑ s, if a = σ s then e' s i else 0) • t a =
        t i - ∑ s, e' s i • t (σ s) := by
    intro t i
    simp only [sub_smul, Finset.sum_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · have key : t = ∑ s, t (σ s) • fun a => algebraMap E L (e' s a) := by
      funext i
      have hi := ht i
      rw [w354342, sub_eq_zero] at hi
      rw [hi, Finset.sum_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, Algebra.smul_def, mul_comm]
    rw [key]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (w563119 (w681963 s))
  · intro i
    rw [w354342]
    induction ht using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      have hj := congrFun (w477261 (e j) (Submodule.subset_span ⟨j, rfl⟩)) i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
      show algebraMap E L (e j i) - ∑ s, e' s i • algebraMap E L (e j (σ s)) = 0
      rw [sub_eq_zero, hj, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_mul, Algebra.smul_def, mul_comm]
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
      rw [add_sub_add_comm, hx, hy, add_zero]
    | smul c x _ hx =>
      have hc : ∀ s, e' s i • (c • x) (σ s) = c * (e' s i • x (σ s)) := fun s => by
        rw [Pi.smul_apply, smul_eq_mul, mul_smul_comm]
      simp only [hc, ← Finset.mul_sum]
      rw [Pi.smul_apply, smul_eq_mul, ← mul_sub, hx, mul_zero]

theorem w989946 (hIS : w794795) {k : Type} [Field k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (hρ : v178736 ρ) (ω : w473788 ρ) (G : ω.w606158)
    (E : Type) [Field E] [Algebra k E] (Γ : AddSubgroup (G.v294081 E)) (hΓ : Γ.FG) :
    ∃ T : Finset E, ∀ O : ValuationSubring E, (∀ t ∈ T, t ∈ O) →
      ∀ γ ∈ Γ, ∀ x, w473788.v294081.v753664 γ x → w737083 ω.Λ O x := by
  classical
  obtain ⟨T₀, hT₀⟩ := hIS k r ι ρ hρ ω G
  obtain ⟨S, hS⟩ := hΓ
  have hch : ∀ P : G.v294081 E, ∃ (o : Fin (r + 1)) (x : Fin (r + 1) → E), ω.w402805 o x ∧ w473788.v294081.v753664 P x :=
    fun P => w473788.v294081.w940428 hρ (P : ω.v294081 E)
  choose w138154 w972207 hxc using hch
  refine ⟨T₀.image (algebraMap k E) ∪ S.biUnion fun P => Finset.univ.image (w972207 P), fun O hO γ hγ x hx => ?_⟩
  obtain ⟨H, hH⟩ := hT₀ E O fun t ht => hO _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht))
  have hle : Γ ≤ H := by
    rw [← hS, AddSubgroup.closure_le]
    intro P hP
    refine (hH P (w972207 P) (hxc P).2).2 ⟨w138154 P, (hxc P).1.1, by rw [(hxc P).1.2.1]; exact one_ne_zero, fun l => ?_⟩
    rw [(hxc P).1.2.1, div_one]
    exact hO _ (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨P, hP, Finset.mem_image_of_mem _ (Finset.mem_univ l)⟩))
  exact (hH γ x hx).1 (hle hγ)

end w618132

open w196361 w711204 w618132

theorem w605088 : w618132 := by
  intro hCK w153368 hSI hIS hFG w393929 k _ _ r ι ρ hρ ω G hSp w144644 _ E K _ _ _ _ _ _ _ o ξ h hξ Γ hΓ hd
  classical
  haveI : IsAlgClosed E := IsAlgClosure.isAlgClosed k
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨⟨m, e, he⟩, C, hN, w357194⟩ := hCK k r ι ρ hρ ω hSp w144644 E K o ξ h hξ
  have hN' : ∀ D : Derivation E K K, w243684 (w594367 (E := E) ω o ξ) D ↔ ∀ f ∈ C, D f = 0 := hN
  have w681963 : ∀ t, (∃ D, w243684 (w594367 (E := E) ω o ξ) D ∧ w594367 ω o ξ D = t) ↔
      t ∈ Submodule.span K (Set.range fun j a => algebraMap E K (e j a)) := he
  obtain ⟨p, lam, w605702⟩ := w705642 e
  have w912840 : ∀ t : Fin ω.g → K, (∀ i, ∑ a, lam i a • t a = 0) →
      ∃ D, w243684 (w594367 (E := E) ω o ξ) D ∧ w594367 ω o ξ D = t :=
    fun t ht => (w681963 t).2 ((w605702 K t).1 ht)
  by_cases w264725 : ∀ D' : Derivation E C C, D' = 0
  · have w225853 : ∀ D : Derivation E K K, w243684 (w594367 (E := E) ω o ξ) D := fun D => (hN' D).2 fun f hf => by
      obtain ⟨c, hc⟩ := w785329 (C := C)
        (w671996.w832477 (K := C) (x := ⟨f, hf⟩) fun D' => by rw [w264725 D']; rfl)
      have hfc : f = algebraMap E K c := by
        rw [IsScalarTower.algebraMap_apply E C K, hc]
        rfl
      rw [hfc, D.map_algebraMap]
    refine ⟨m, e, fun t => ?_⟩
    rw [← w681963 t]
    exact ⟨fun ⟨D, _, hD⟩ => ⟨D, w225853 D, hD⟩, fun ⟨D, _, hD⟩ => ⟨D, trivial, hD⟩⟩
  · push_neg at w264725
    obtain ⟨D', hD'⟩ := w264725
    have hmax : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range := by
      intro f hf
      refine ⟨⟨f, w357194 f fun D hD => ?_⟩, rfl⟩
      obtain ⟨v, w573381⟩ := w671996.w141057 (C := C) D fun c => (hN' D).1 hD _ c.2
      rw [← w573381]
      exact hf v
    have w629422 : ∀ (v : Derivation C K K) i, ∑ a, lam i a • ω.v080867 a o ξ v = 0 := by
      intro v i
      have w974297 : w243684 (w594367 (E := E) ω o ξ) (v.restrictScalars E) :=
        (hN' _).2 fun f hf => v.map_algebraMap ⟨f, hf⟩
      exact (w605702 K _).2 ((w681963 _).1 ⟨_, w974297, rfl⟩) i
    have w044605 : ∀ t : Fin ω.g → E, (∀ i, ∑ a, lam i a * t a = 0) → t ∈ Submodule.span E (Set.range e) := by
      intro t ht
      have h1 := (w605702 E t).1 fun i => by simpa [smul_eq_mul] using ht i
      simpa using h1
    have w000881 : ∀ j, ∃ v : Derivation C K K, ∀ a, ω.v080867 a o ξ v = algebraMap E K (e j a) := by
      intro j
      obtain ⟨D, hD, w739702⟩ := (w681963 _).2 (Submodule.subset_span ⟨j, rfl⟩)
      obtain ⟨v, w573381⟩ := w671996.w141057 (C := C) D fun c => (hN' D).1 hD _ c.2
      refine ⟨v, fun a => ?_⟩
      rw [show (⇑v : K → K) = ⇑D from funext w573381]
      exact (w477108 ω o ξ D a).symm.trans (congrFun w739702 a)
    obtain ⟨N, n, o', y, hy, hcov⟩ := w153368 k r ι ρ hρ ω G hSp w144644 E C K o ξ h hξ hmax m p e lam w044605 w629422 w000881
    obtain ⟨j₀, -⟩ := hcov ⊤ (fun _ => ValuationSubring.mem_top _)
      ⟨o, h.1, by rw [h.2.1]; exact one_ne_zero, fun _ => ValuationSubring.mem_top _⟩
    haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap E K).injective
    set w : Derivation E C C → Fin p → C :=
      fun D i => (n j₀ : C)⁻¹ * ∑ a, lam i a • ω.v080867 a (o' j₀) (y j₀) D
    have hrel : ∀ (D : Derivation E K K) (D' : Derivation E C C),
        (∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) →
        ∀ i, algebraMap C K (w D' i) = 1 • ∑ a, lam i a • ω.v080867 a o ξ D := by
      intro D D' hD i
      have h1 := (hy j₀).2.2 D D' hD i
      have w143865 : (n j₀ : K) ≠ 0 := Nat.cast_ne_zero.2 (hy j₀).1.ne'
      show algebraMap C K ((n j₀ : C)⁻¹ * ∑ a, lam i a • ω.v080867 a (o' j₀) (y j₀) D') = _
      rw [map_mul, map_inv₀, map_natCast, h1, one_smul, nsmul_eq_mul, inv_mul_cancel_left₀ w143865]
    have w510619 : ∀ j (D' : Derivation E C C) i,
        ∑ a, lam i a • ω.v080867 a (o' j) (y j) D' = n j • w D' i := by
      intro j D' i
      apply (algebraMap C K).injective
      obtain ⟨D, hD⟩ := w671996.w924966 (K := K) D'
      rw [(hy j).2.2 D D' hD i, map_nsmul, hrel D D' hD i, one_smul]
    obtain ⟨F, w995398, w917678⟩ := hFG k r ι ρ hρ ω G E Γ hΓ
    obtain ⟨F', w687721, -, w035851⟩ := w255103 ξ hξ (fun j l => algebraMap C K (y j l)) F w995398
    obtain ⟨T₁, hT₁⟩ := w989946 hIS hρ ω G E Γ hΓ
    obtain ⟨T₂, hT₂⟩ := hSI r N ω.Λ E K (w802733 ξ fun j l => algebraMap C K (y j l)) fun O hO hint => hcov O hO hint
    obtain ⟨q, hq, w904699⟩ := w393929 k r ι ρ hρ ω E C N p n o' (fun i => y i.1 i.2) lam w
      (fun j => ⟨(hy j).1, (hy j).2.1, w510619 j⟩) ⟨D', hD'⟩
      (fun _ h0 => w116743 (w' := w) hN' w912840 one_pos hrel hSp h hξ h0)
      (fun _ hs => w585561 (w' := w) hN' w912840 one_pos hrel hSp w144644 h hξ hs) F' w687721 (T₁ ∪ T₂)
    have w994600 : ∀ q₁ : MvPolynomial (Fin N × Fin (r + 1)) E,
        aeval (w802733 ξ fun j l => algebraMap C K (y j l)) (rename (fun i => (some i.1, i.2)) q₁) =
          algebraMap C K (aeval (fun i => y i.1 i.2) q₁) := by
      intro q₁
      rw [aeval_rename, ← aeval_algebraMap_apply]
      rfl
    obtain ⟨q₀, hq₀, hx₀⟩ := w035851 (rename (fun i => (some i.1, i.2)) q) (by
      rw [w994600]
      exact (map_ne_zero _).2 hq)
    obtain ⟨γ, hγ, x, hx, hxq, w424068⟩ := hd q₀ hq₀
    have hxo : x o = 1 := by
      have h1 := w424068 (X o - 1) (by simp [h.2.1])
      simpa [sub_eq_zero] using h1
    obtain ⟨x', w263966, w895565, w117079, w575199, w845003⟩ := hx₀ x (fun l => w917678 γ hγ x o hx hxo l) hxq w424068
    obtain ⟨O, w903384, hnot⟩ := w904699 (fun i => x' (some i.1, i.2)) (fun i => w895565 _)
      (fun q₁ hq₁ => by
        have h1 := w117079 (rename (fun i => (some i.1, i.2)) q₁) (by rw [w994600, hq₁, map_zero])
        rw [aeval_rename] at h1
        exact h1)
      (by
        rw [aeval_rename] at w845003
        exact w845003)
    have hint : w737083 ω.Λ O x := hT₁ O (fun t ht => w903384 t (Finset.mem_union_left _ ht)) γ hγ x hx
    have hint' : w737083 ω.Λ O fun l => x' (none, l) := by
      have h1 : (fun l => x' (none, l)) = x := funext w263966
      rw [h1]
      exact hint
    obtain ⟨j, hj⟩ := hT₂ x' w117079 w575199 O (fun t ht => w903384 t (Finset.mem_union_right _ ht)) hint'
    exact (hnot j hj).elim

end w387988.w430892
