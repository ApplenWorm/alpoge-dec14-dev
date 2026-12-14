import P.M10960
noncomputable section
namespace w439130.w618655.w364211
open w902588
set_option linter.unusedSectionVars false

theorem w984803 {P : Type} [v074912 P] {g : P → ℕ} (tg : w733139 g) : w733139 fun π => 2 * g π + 1 :=
  ((w733139.const 2).mul tg).add (.const 1)

theorem w769710 (pb : w141098) {Γ : w289150} {C : ∀ π, Γ.X π → w523303}
    {R : ∀ π x, w877358 ℂ (C π x).K → Prop} (hc : w628217 Γ C)
    (hR : ∀ (Γ' : w289150) (ρ : Hom Γ' Γ) Q, w507035 Γ' (ρ.v539520 C) Q →
      v282432 Γ' fun π x => R (ρ.par π) (ρ.pt x) (Q π x)) : v282432 Γ fun π x => ∃ Q, R π x Q := by
  refine v282432.congr (pb.ex (W := fun _ => Unit) (R := fun π x Q => R π x (Q ())) hc (w133511.const Unit)
    fun Γ' ρ Q hQ => hR Γ' ρ _ (hQ.v601682 (Hom.v419109 Γ') fun _ => ())) fun π x => ?_
  exact ⟨fun ⟨Q, h⟩ => ⟨fun _ => Q, h⟩, fun ⟨Q, h⟩ => ⟨_, h⟩⟩

theorem w023249 (dl : w081967) (pb : w141098) {Γ : w289150} {C : ∀ π, Γ.X π → w523303}
    {R : ∀ π x, w877358 ℂ (C π x).K → Prop} (hc : w628217 Γ C)
    (hR : ∀ (Γ' : w289150) (ρ : Hom Γ' Γ) Q, w507035 Γ' (ρ.v539520 C) Q →
      v282432 Γ' fun π x => R (ρ.par π) (ρ.pt x) (Q π x)) : v282432 Γ fun π x => ∀ Q, R π x Q :=
  v282432.congr (dl.not (w769710 pb (R := fun π x Q => ¬R π x Q) hc fun Γ' ρ Q hQ => dl.not (hR Γ' ρ Q hQ)))
    fun _ _ => not_exists_not.symm

theorem w157902 (fd : w050295) (dl : w081967) (kl : w123192) (pb : w141098) {Γ : w289150}
    {C : ∀ π, Γ.X π → w523303} {Q Q' : ∀ π x, w877358 ℂ (C π x).K} (hc : w628217 Γ C) (hQ : w507035 Γ C Q)
    (hQ' : w507035 Γ C Q') : v282432 Γ fun π x => Q π x = Q' π x := by
  obtain ⟨g, tg, hg⟩ := kl.w252323 hc
  refine v282432.congr (kl.w846684 (R := fun π x f => (Q π x).v494659 1 f → (Q' π x).v494659 1 f) (fun π => g π + 1) hc
    (tg.add (.const 1)) ?_ fun Γ' ρ f hf => dl.imp (pb.zero (hc.pull ρ) (hQ.pull ρ) hf)
      (pb.zero (hc.pull ρ) (hQ'.pull ρ) hf)) fun π x => ?_
  · intro π x h
    obtain ⟨w085608, w805890, w029106⟩ := (fd ℂ (C π x).K).single (Q π x)
    have e : Q' π x = Q π x :=
      (w029106 _).1 (h w085608 (w805890.trans (Nat.add_le_add_right (hg π x) 1)) ((w029106 _).2 rfl))
    exact fun f hf => e ▸ hf
  · constructor
    · intro e f hf
      exact e ▸ hf
    · intro h
      obtain ⟨w085608, -, w029106⟩ := (fd ℂ (C π x).K).single (Q π x)
      exact ((w029106 _).1 (h w085608 ((w029106 _).2 rfl))).symm

section
variable {K : Type} [Field K] [Algebra ℂ K] [w030724 ℂ K]

theorem w931961 (L : w325526) (P : w877358 ℂ K) (f : K) :
    P.v494659 0 f ↔ ∃ c : ℂ, P.v494659 1 (f - algebraMap ℂ K c) := by
  constructor
  · intro h
    exact ⟨_, L.w701526 ℂ K P f h⟩
  · rintro ⟨c, hc⟩
    have h1 : P.v494659 0 (algebraMap ℂ K c) := by
      by_cases c0 : c = 0
      · left
        simp [c0]
      · exact Or.inr (w621130 L P c0).ge
    have := w778331 L P (w826404 P (by norm_num) hc) h1
    rwa [sub_add_cancel] at this

theorem w837297 (L : w325526) (P : w877358 ℂ K) (f : K) (a : ℂ) :
    a = P.val f ↔ P.v494659 1 (f - algebraMap ℂ K a) ∨ (¬P.v494659 0 f ∧ a = 0) := by
  constructor
  · rintro rfl
    by_cases h : P.v494659 0 f
    · exact Or.inl (L.w701526 ℂ K P f h)
    · refine Or.inr ⟨h, ?_⟩
      unfold w877358.val
      rw [dif_neg]
      exact fun hc => h ((w931961 L P f).2 hc)
  · rintro (h | ⟨h, rfl⟩)
    · have h0 : P.v494659 0 f := (w931961 L P f).2 ⟨a, h⟩
      have w573381 := L.w701526 ℂ K P f h0
      have := w305260 L P w573381 h
      rw [sub_sub_sub_cancel_left, ← map_sub] at this
      by_contra w713276
      exact w784327 L P (sub_ne_zero.2 w713276) this
    · unfold w877358.val
      rw [dif_neg]
      exact fun hc => h ((w931961 L P f).2 hc)

theorem w145886 (L : w325526) (P : w877358 ℂ K) {u t : K} (hu : u ≠ 0) (ht : P.v121985 t = 1)
    (h : P.v494659 1 t → P.v494659 0 (t / u)) : P.v121985 u ≤ 1 := by
  have w846707 := w855743 P ht
  have h1 := h (Or.inr ht.ge)
  rw [v364476 P (div_ne_zero w846707 hu), w620740 L P w846707 hu, ht] at h1
  omega

theorem w380427 (L : w325526) (P : w877358 ℂ K) {u : K} (hu : u ≠ 0) (h : P.v121985 u ≤ 1) (f : K)
    (hf : P.v494659 1 f) : P.v494659 0 (f / u) := by
  by_cases w085608 : f = 0
  · left
    simp [w085608]
  · rw [v364476 P w085608] at hf
    rw [v364476 P (div_ne_zero w085608 hu), w620740 L P w085608 hu]
    omega

theorem w119314 (L : w325526) (P : w877358 ℂ K) (u : K) :
    P.v121985 u = 1 ↔ u ≠ 0 ∧ P.v494659 1 u ∧ ∀ f, P.v494659 1 f → P.v494659 0 (f / u) := by
  constructor
  · intro h
    have hu := w855743 P h
    exact ⟨hu, Or.inr h.ge, w380427 L P hu h.le⟩
  · rintro ⟨hu, h1, h2⟩
    obtain ⟨t, ht⟩ := L.w477299 ℂ K P
    have := w145886 L P hu ht (h2 t)
    rw [v364476 P hu] at h1
    omega

theorem w703965 (L : w325526) (P : w877358 ℂ K) {t : K} (ht : P.v121985 t = 1) (n : ℤ) (f : K) :
    P.v494659 n f ↔ P.v494659 0 (f / t ^ n) := by
  have w846707 := w855743 P ht
  by_cases w085608 : f = 0
  · simp [w085608, w877358.v494659]
  · have hp : t ^ n ≠ 0 := zpow_ne_zero _ w846707
    rw [v364476 P w085608, v364476 P (div_ne_zero w085608 hp), w620740 L P w085608 hp, w674486 L P w846707, ht]
    omega

theorem w520643 (L : w325526) (P : w877358 ℂ K) (n : ℤ) (f : K) :
    P.v494659 n f ↔ ∃ t, P.v121985 t = 1 ∧ P.v494659 0 (f / t ^ n) := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := L.w477299 ℂ K P
    exact ⟨t, ht, (w703965 L P ht n f).1 h⟩
  · rintro ⟨t, ht, h⟩
    exact (w703965 L P ht n f).2 h

theorem w940365 (P : w877358 ℂ K) (f : K) : P.v121985 f = 0 ↔ f = 0 ∨ (P.v494659 0 f ∧ ¬P.v494659 1 f) := by
  by_cases w085608 : f = 0
  · simp [w085608, v511322]
  · rw [v364476 P w085608, v364476 P w085608]
    simp only [w085608, false_or]
    constructor <;> intro h <;> omega

theorem w255496 (L : w325526) (X : Frame ℂ K) (P : w877358 ℂ K) :
    X.K P = 0 ↔ ∃ u, P.v121985 u = 1 ∧ P.v121985 (X.D u) = 0 := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := L.w477299 ℂ K P
    have := L.w381394 ℂ K X P u hu
    exact ⟨u, hu, by omega⟩
  · rintro ⟨u, hu, h⟩
    rw [L.w381394 ℂ K X P u hu, h, neg_zero]

end

variable {Γ : w289150} {C : ∀ π, Γ.X π → w523303} {Q : ∀ π x, w877358 ℂ (C π x).K} {φ : ∀ π x, (C π x).K}

theorem w511568 (L : w325526) (dl : w081967) (kl : w123192) (pb : w141098) (hc : w628217 Γ C) (hQ : w507035 Γ C Q) (hφ : w490344 Γ C φ) :
    v282432 Γ fun π x => (Q π x).v494659 0 (φ π x) := by
  refine v282432.congr ?_ fun π x => w931961 L (Q π x) (φ π x)
  exact dl.w194671 fun Γ' ρ a ha => pb.zero (hc.pull ρ) (hQ.pull ρ)
    (kl.sub (hc.pull ρ) (hφ.pull ρ) (kl.const (hc.pull ρ) ha))

theorem w985075 (L : w325526) (dl : w081967) (w344057 : w285275) (kl : w123192) (pb : w141098) (hc : w628217 Γ C) (hQ : w507035 Γ C Q) (hφ : w490344 Γ C φ) :
    w537421 Γ fun π x => (Q π x).val (φ π x) := by
  refine w344057.graph fun Γ' ρ a ha => ?_
  have hc' := hc.pull ρ
  refine v282432.congr ?_ fun π x => w837297 L _ _ _
  exact dl.or (pb.zero hc' (hQ.pull ρ) (kl.sub hc' (hφ.pull ρ) (kl.const hc' ha)))
    (dl.and (dl.not (w511568 L dl kl pb hc' (hQ.pull ρ) (hφ.pull ρ))) (w344057.eq ha w344057.zero))

theorem w803096 (L : w325526) (dl : w081967) (fd : w050295) (kl : w123192) (pb : w141098) (hc : w628217 Γ C) (hQ : w507035 Γ C Q) (hφ : w490344 Γ C φ) :
    v282432 Γ fun π x => (Q π x).v121985 (φ π x) = 1 := by
  obtain ⟨g, tg, hg⟩ := kl.w252323 hc
  refine v282432.congr ?_ fun π x => w119314 L (Q π x) (φ π x)
  refine dl.and (dl.not (kl.eq hc hφ (kl.zero hc))) (dl.and (pb.zero hc hQ hφ) ?_)
  refine kl.w846684 (fun π => 2 * g π + 1) hc (w984803 tg) ?_ fun Γ' ρ f hf =>
    dl.imp (pb.zero (hc.pull ρ) (hQ.pull ρ) hf)
      (w511568 L dl kl pb (hc.pull ρ) (hQ.pull ρ) (kl.div (hc.pull ρ) hf (hφ.pull ρ)))
  intro π x h
  by_cases hu : φ π x = 0
  · intro f _
    rw [hu, div_zero]
    exact w874764 _ _
  · obtain ⟨t, htd, ht⟩ := (fd ℂ (C π x).K).param (Q π x)
    exact w380427 L _ hu (w145886 L _ hu ht (h t (htd.trans (by have := hg π x; omega))))

theorem w664995 (L : w325526) (dl : w081967) (fd : w050295) (kl : w123192) (pb : w141098) {n : Γ.P → ℤ} (hc : w628217 Γ C) (w482155 : w733139 n) (hQ : w507035 Γ C Q) (hφ : w490344 Γ C φ) :
    v282432 Γ fun π x => (Q π x).v494659 (n π) (φ π x) := by
  obtain ⟨g, tg, hg⟩ := kl.w252323 hc
  refine v282432.congr ?_ fun π x => w520643 L (Q π x) (n π) (φ π x)
  refine kl.w194671 (fun π => 2 * g π + 1) hc (w984803 tg) ?_ fun Γ' ρ t ht =>
    dl.and (w803096 L dl fd kl pb (hc.pull ρ) (hQ.pull ρ) ht)
      (w511568 L dl kl pb (hc.pull ρ) (hQ.pull ρ)
        (kl.div (hc.pull ρ) (hφ.pull ρ) (kl.zpow (hc.pull ρ) ht (w482155.comp ρ.w050328))))
  rintro π x t ⟨ht, h⟩
  obtain ⟨t', htd, ht'⟩ := (fd ℂ (C π x).K).param (Q π x)
  exact ⟨t', htd.trans (by have := hg π x; omega), ht', (w703965 L _ ht' _ _).1 ((w703965 L _ ht _ _).2 h)⟩

theorem w834631 (L : w325526) (dl : w081967) (kl : w123192) (pb : w141098) (hc : w628217 Γ C) (hQ : w507035 Γ C Q) (hφ : w490344 Γ C φ) :
    v282432 Γ fun π x => (Q π x).v121985 (φ π x) = 0 := by
  refine v282432.congr ?_ fun π x => w940365 (Q π x) (φ π x)
  exact dl.or (kl.eq hc hφ (kl.zero hc))
    (dl.and (w511568 L dl kl pb hc hQ hφ) (dl.not (pb.zero hc hQ hφ)))

theorem w315910 (L : w325526) (dl : w081967) (fd : w050295) (kl : w123192) (pb : w141098) {X : ∀ π x, Frame ℂ (C π x).K} (hc : w628217 Γ C) (hX : w490344 Γ C fun π x => (X π x).x)
    (hQ : w507035 Γ C Q) : v282432 Γ fun π x => (X π x).K (Q π x) = 0 := by
  obtain ⟨g, tg, hg⟩ := kl.w252323 hc
  refine v282432.congr ?_ fun π x => w255496 L (X π x) (Q π x)
  refine kl.w194671 (fun π => 2 * g π + 1) hc (w984803 tg) ?_ fun Γ' ρ u hu =>
    dl.and (w803096 L dl fd kl pb (hc.pull ρ) (hQ.pull ρ) hu)
      (w834631 L dl kl pb (hc.pull ρ) (hQ.pull ρ) (kl.w107538 (hc.pull ρ) (hX.pull ρ) hu))
  rintro π x u ⟨hu, h⟩
  obtain ⟨t, htd, ht⟩ := (fd ℂ (C π x).K).param (Q π x)
  have e1 := L.w381394 ℂ _ (X π x) (Q π x) u hu
  have e2 := L.w381394 ℂ _ (X π x) (Q π x) t ht
  exact ⟨t, htd.trans (by have := hg π x; omega), ht, by omega⟩

end w439130.w618655.w364211
