module
public import P.M73159
public import P.M29208
public import P.M44806
public import P.M07723

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped BigOperators NumberField
noncomputable section

namespace w883580.Field.v690086.w281456
open w883580.Field w357961

variable {L : Type} [Field L] [NumberField L]

theorem w357747 (P : Nat.Primes) (hP : w767388 L P) :
    Nat.card (𝓞 L →+* w637941 P) = Module.finrank ℚ L := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact w883580.Field.w379014 (L := L) (P : ℕ) hP

theorem w431534 (P : Nat.Primes) (hP : w767388 L P) : Finite (𝓞 L →+* w637941 P) := by
  apply Nat.finite_of_card_ne_zero
  rw [w357747 P hP]
  exact (Module.finrank_pos (R := ℚ) (M := L)).ne'

theorem w059386 (S : Finset Nat.Primes) : {p : v921748 L | p.1.P ∈ S}.Finite := by
  haveI : ∀ P : {P : Nat.Primes // P ∈ S ∧ w767388 L P}, Finite (𝓞 L →+* w637941 P.1) :=
    fun P => w431534 P.1 P.2.2
  haveI : Finite {P : Nat.Primes // P ∈ S ∧ w767388 L P} :=
    ((S.finite_toSet).subset fun P hP => hP.1).to_subtype
  refine (Set.finite_range (fun x : (Σ P : {P : Nat.Primes // P ∈ S ∧ w767388 L P}, (𝓞 L →+* w637941 P.1)) =>
    (⟨⟨x.1.1, x.2⟩, x.1.2.2⟩ : v921748 L))).subset ?_
  rintro ⟨⟨P, ι⟩, hg⟩ hP
  exact ⟨⟨⟨P, hP, hg⟩, ι⟩, rfl⟩

theorem w525594 (T : Finset (v921748 L)) (P : Nat.Primes) (hP : w767388 L P)
    (R : (𝓞 L →+* w637941 P) → Prop) (hT : ∀ ι, (⟨⟨P, ι⟩, hP⟩ : v921748 L) ∈ T ↔ R ι) :
    (T.filter (fun p => p.1.P = P)).card = Nat.card {ι // R ι} := by
  rw [← Nat.card_eq_finsetCard]
  symm
  refine Nat.card_eq_of_bijective
    (fun ι => (⟨⟨⟨P, ι.1⟩, hP⟩, Finset.mem_filter.2 ⟨(hT ι.1).2 ι.2, rfl⟩⟩ :
      (T.filter (fun p => p.1.P = P) : Set (v921748 L)))) ⟨?_, ?_⟩
  · intro a b h
    have h1 := congrArg (fun p : v921748 L => p.1) (Subtype.ext_iff.1 h)
    exact Subtype.ext (eq_of_heq (Pair.mk.inj h1).2)
  · rintro ⟨⟨⟨P', ι⟩, hg⟩, hm⟩
    obtain ⟨w459353, w717890⟩ := Finset.mem_filter.1 hm
    change P' = P at w717890
    subst w717890
    exact ⟨⟨ι, (hT ι).1 w459353⟩, rfl⟩

theorem w327463 (T : Finset (v921748 L)) (P : Nat.Primes) (hP : ¬ w767388 L P) :
    (T.filter (fun p => p.1.P = P)).card = 0 :=
  Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun p _ hp => hP (hp ▸ p.2))

end w883580.Field.v690086.w281456

namespace w883580.Field.v690086
open w883580.Field w883580.Field.v690086.w281456 w357961

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def w899822 (σ : L ≃ₐ[ℚ] L) (S : Finset Nat.Primes) : Finset (v921748 L) :=
  if h : {p : v921748 L | p.1.P ∈ S ∧ ∀ x : 𝓞 L, p.1.ι (σ • x) = p.1.ι x ^ (p.1.P : ℕ)}.Finite then h.toFinset else ∅

open Classical in
def w247074 (S : Finset Nat.Primes) : Finset (v921748 L) :=
  if h : {p : v921748 L | p.1.P ∈ S}.Finite then h.toFinset else ∅

theorem w463148 (σ : L ≃ₐ[ℚ] L) (S : Finset Nat.Primes) (p : v921748 L) :
    p ∈ w899822 σ S ↔ p.1.P ∈ S ∧ ∀ x : 𝓞 L, p.1.ι (σ • x) = p.1.ι x ^ (p.1.P : ℕ) := by
  unfold w899822
  rw [dif_pos ((w059386 S).subset fun q hq => hq.1), Set.Finite.mem_toFinset]
  rfl

theorem w178594 (S : Finset Nat.Primes) (p : v921748 L) : p ∈ w247074 S ↔ p.1.P ∈ S := by
  unfold w247074
  rw [dif_pos (w059386 S), Set.Finite.mem_toFinset]
  rfl

theorem w693200 (σ : L ≃ₐ[ℚ] L) (S : Finset Nat.Primes) (f : Nat.Primes → ℝ) :
    ∑ p ∈ w899822 σ S, Real.log (p.1.P : ℕ) / Module.finrank ℚ L * f p.1.P =
      ∑ P ∈ S, w761053 L σ (P : ℕ) * Real.log (P : ℕ) * f P := by
  classical
  have hd : (Module.finrank ℚ L : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := L)).ne'
  rw [← Finset.sum_fiberwise_of_maps_to (s := w899822 σ S) (t := S) (g := fun p : v921748 L => p.1.P)
    (fun p hp => ((w463148 σ S p).1 hp).1)]
  beta_reduce
  refine Finset.sum_congr rfl fun P w572634 => ?_
  rw [Finset.sum_congr rfl (g := fun _ => Real.log (P : ℕ) / Module.finrank ℚ L * f P)
    (fun p hp => by rw [(Finset.mem_filter.1 hp).2]), Finset.sum_const, nsmul_eq_mul]
  by_cases hP : w767388 L P
  · rw [w525594 (w899822 σ S) P hP (fun ι => ∀ x : 𝓞 L, ι (σ • x) = ι x ^ (P : ℕ))
      (fun ι => by rw [w463148]; exact and_iff_right w572634)]
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    have hF : w761053 L σ (P : ℕ) =
        (Nat.card {ι : 𝓞 L →+* w637941 P // ∀ x : 𝓞 L, ι (σ • x) = ι x ^ (P : ℕ)} : ℝ) /
          Module.finrank ℚ L :=
      w883580.w799234 (L := L) hP σ
    rw [hF]
    field_simp
  · have h0 : w761053 L σ (P : ℕ) = 0 := by
      unfold w761053
      rw [if_neg]
      rintro ⟨_, h⟩
      exact hP h
    rw [w327463 (w899822 σ S) P hP, h0]
    simp

open Classical in
theorem w023617 (S : Finset Nat.Primes) (f : Nat.Primes → ℝ) :
    ∑ p ∈ w247074 (L := L) S, Real.log (p.1.P : ℕ) / Module.finrank ℚ L * f p.1.P =
      ∑ P ∈ S.filter (fun P => w767388 L P), Real.log (P : ℕ) * f P := by
  have hd : (Module.finrank ℚ L : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := L)).ne'
  rw [← Finset.sum_fiberwise_of_maps_to (s := w247074 (L := L) S) (t := S) (g := fun p : v921748 L => p.1.P)
    (fun p hp => (w178594 S p).1 hp), Finset.sum_filter]
  beta_reduce
  refine Finset.sum_congr rfl fun P w572634 => ?_
  rw [Finset.sum_congr rfl (g := fun _ => Real.log (P : ℕ) / Module.finrank ℚ L * f P)
    (fun p hp => by rw [(Finset.mem_filter.1 hp).2]), Finset.sum_const, nsmul_eq_mul]
  by_cases hP : w767388 L P
  · rw [w525594 (w247074 S) P hP (fun _ => True)
      (fun ι => by rw [w178594]; exact iff_true_intro w572634),
      Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial), w357747 P hP, if_pos hP]
    field_simp
  · rw [w327463 (w247074 S) P hP, if_neg hP]
    simp

end w883580.Field.v690086
