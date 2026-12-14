module

public import P.M24690
public import P.M18057

@[expose] public section

open Filter Finsupp
noncomputable section
namespace w357961.w560388
open w903466 w357961.w080701
variable {p m : ℕ}

abbrev w777565 (p m : ℕ) (S : Set ℕ) : w943200 p m := Finsupp.supported _ _ S

theorem w257459 {S : Set ℕ} {v : w617383 p m} : v ∈ w777565 p m S ↔ ∀ l, l ∉ S → v l = 0 := Finsupp.mem_supported' _ _

theorem w344370 {S : Set ℕ} {l : ℕ} (h : l ∈ S) : (v663444 l : w617383 p m) ∈ w777565 p m S :=
  Finsupp.single_mem_supported _ _ h

theorem w647857 {S T : Set ℕ} (h : S ⊆ T) : w777565 p m S ≤ w777565 p m T := Finsupp.supported_mono h

theorem w056909 {S : Set ℕ} {f : w617383 p m →ₗ[ZMod (p ^ (m + 1))] w617383 p m} {N : w943200 p m}
    (h : ∀ l ∈ S, f (v663444 l) ∈ N) : (w777565 p m S).map f ≤ N := by
  rw [w777565, Finsupp.supported_eq_span_single, Submodule.map_span_le]
  rintro _ ⟨l, hl, rfl⟩
  exact h l hl

theorem v094646 {B : w943200 p m} {f g : w617383 p m →ₗ[ZMod (p ^ (m + 1))] w617383 p m} (h : ∀ v ∈ B, f v = g v) :
    B.map f = B.map g :=
  SetLike.coe_injective (Set.image_congr h)

theorem w487359 {B : w943200 p m} (h : B.FG) : ∃ s : Finset ℕ, B ≤ w777565 p m s := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨t.biUnion Finsupp.support, Submodule.span_le.2 fun v w573381 => ?_⟩
  exact (Finsupp.mem_supported _ _).2 (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem Finsupp.support w573381))

theorem w053686 (s : Finset ℕ) (w : ℕ → ℤ) : ∃ k : ℕ →₀ ℤ, ∀ l ∈ s, k l = w l :=
  ⟨Finsupp.indicator s fun l _ => w l, fun _ hl => Finsupp.indicator_of_mem hl _⟩

def v959090 (S : Set ℕ) [DecidablePred (· ∈ S)] : w617383 p m →ₗ[ZMod (p ^ (m + 1))] w617383 p m where
  toFun := Finsupp.filter (· ∈ S)
  map_add' _ _ := Finsupp.filter_add
  map_smul' _ _ := Finsupp.filter_smul

theorem w346070 (S : Set ℕ) [DecidablePred (· ∈ S)] (v : w617383 p m) (l : ℕ) :
    v959090 S v l = if l ∈ S then v l else 0 := rfl

theorem w921386 {S : Set ℕ} [DecidablePred (· ∈ S)] {v : w617383 p m} (h : v ∈ w777565 p m S) : v959090 S v = v := by
  ext l
  rw [w346070]
  split_ifs with hl
  · rfl
  · exact (w257459.1 h l hl).symm

theorem w607029 {S : Set ℕ} [DecidablePred (· ∈ S)] {v : w617383 p m} (h : v ∈ w777565 p m Sᶜ) : v959090 S v = 0 := by
  ext l
  rw [w346070]
  split_ifs with hl
  · exact w257459.1 h l (not_not.2 hl)
  · rfl

theorem w310035 (a : ℕ) (v : w617383 p m) (l : ℕ) : w314679 a v l = if l = a then 0 else v l := by
  by_cases h : l = a <;> simp [w314679, h]

def w663158 (φ : w617383 p m →ₗ[ZMod (p ^ (m + 1))] w617383 p m) (h2 : ∀ v, φ (φ v) = 0) (h0 : ∀ᶠ l in atTop, φ (v663444 l) = 0) :
    w234091 p m :=
  ⟨{ LinearMap.id + φ with
      invFun := fun v => v - φ v
      left_inv := fun v => by simp [h2]
      right_inv := fun v => by simp [h2] },
    h0.mono fun l hl => by
      change v663444 l + φ (v663444 l) = v663444 l
      rw [hl, add_zero]⟩

theorem w241817 {φ : w617383 p m →ₗ[ZMod (p ^ (m + 1))] w617383 p m} (h2 : ∀ v, φ (φ v) = 0)
    (h0 : ∀ᶠ l in atTop, φ (v663444 l) = 0) {k : ℕ →₀ ℤ} (hk : ∀ l, φ (v663444 l) ∈ w796965 p m k (k l)) :
    w161170 (w663158 φ h2 h0) k k := by
  intro c
  have hφ : ∀ v ∈ w796965 p m k c, φ v ∈ w796965 p m k c := fun v w573381 =>
    w056909 (S := {l | k l = c}) (fun l (hl : k l = c) => hl ▸ hk l) ⟨v, w573381, rfl⟩
  refine le_antisymm ?_ fun v w573381 => ⟨v - φ v, sub_mem w573381 (hφ v w573381), ?_⟩
  · rintro _ ⟨v, w573381, rfl⟩
    exact add_mem w573381 (hφ v w573381)
  · exact (w663158 φ h2 h0).1.apply_symm_apply v

variable [Fact p.Prime] {Ω : w322504.{0} (w702044 p)} {κ : ℝ} {X : w248723 m Ω κ}

theorem w474322 {N N' : w943200 p m} (h : N'.FG) (le : N ≤ N') : N.FG := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact h.of_le le

namespace w248723
namespace w631435
variable {k k' : ℕ →₀ ℤ} {B : w943200 p m}

theorem congr (hB : B.FG) (e : B ≤ w777565 p m {l | k l = k' l}) (h : X.w631435 k B) : X.w631435 k' B := by
  have h0 : X.w631435 (k' - k) B := w043923 (.inl hB) <| w417160 (c := 0) <|
    e.trans <| w647857 fun l (hl : k l = k' l) => show (k' - k) l = 0 by simp [hl]
  simpa using h.add h0

theorem v407508 (hB : B.FG) (h : X.w631435 k B) (s : Finset ℕ) : X.w631435 k (B.map (v959090 (↑s)ᶜ)) := by
  induction s using Finset.induction_on with
  | empty =>
    have : (v959090 (↑(∅ : Finset ℕ))ᶜ : w617383 p m →ₗ[_] _) = LinearMap.id := by
      ext1 v; ext1; ext l; simp [w346070]
    rwa [this, Submodule.map_id]
  | insert a s _ ih =>
    have e : (v959090 (↑(insert a s))ᶜ : w617383 p m →ₗ[_] _) = w314679 a ∘ₗ v959090 (↑s)ᶜ := by
      refine LinearMap.ext fun v => Finsupp.ext fun l => ?_
      by_cases hl : l = a <;> simp [w346070, w310035, hl]
    rw [e, Submodule.map_comp]
    refine (ih.proj (hB.map _) a).congr ((hB.map _).map _) ?_
    rintro _ ⟨v, -, rfl⟩
    refine w257459.2 fun l hl => ?_
    by_cases hla : l = a
    · simp [w310035, hla]
    · exact absurd (Finsupp.erase_ne hla) hl

theorem v036057 (hB : B.FG) (h : X.w631435 k B) (s : Finset ℕ) : X.w631435 k (B ⊓ w777565 p m (↑s)ᶜ) := by
  induction s using Finset.induction_on with
  | empty => simpa [w777565] using h
  | insert a s _ ih =>
    have e : B ⊓ w777565 p m (↑(insert a s))ᶜ = B ⊓ w777565 p m (↑s)ᶜ ⊓ hyp 1 a := by
      ext v
      simp only [Submodule.mem_inf, w257459, w705900, Set.mem_compl_iff, not_not, Finset.mem_coe,
        Finset.forall_mem_insert]
      tauto
    rw [e]
    refine (ih.v467638 (w474322 hB inf_le_left) a).congr (w474322 hB (inf_le_left.trans inf_le_left)) ?_
    rintro v ⟨-, w573381⟩
    refine w257459.2 fun l hl => ?_
    by_cases hla : l = a
    · exact hla ▸ w705900.1 w573381
    · exact absurd (Finsupp.erase_ne hla) hl

theorem w639897 (hB : B.FG) {s : Finset ℕ} (hs : B ≤ w777565 p m s) {f : w617383 p m →ₗ[ZMod (p ^ (m + 1))] w617383 p m}
    (hf : ∀ l ∈ s, f (v663444 l) ∈ w777565 p m (↑s)ᶜ) (hk : ∀ l ∈ s, f (v663444 l) ∈ w796965 p m k (k l)) (h : X.w631435 k B) :
    X.w631435 k (B.map f) := by
  set φ : w617383 p m →ₗ[ZMod (p ^ (m + 1))] w617383 p m := f ∘ₗ v959090 (↑s) with hφ
  have off : ∀ l, l ∉ s → φ (v663444 l) = 0 := fun l hl => by
    rw [hφ, LinearMap.comp_apply, w607029 (w344370 hl), map_zero]
  have on : ∀ v ∈ w777565 p m s, φ v = f v := fun v w573381 => by rw [hφ, LinearMap.comp_apply, w921386 w573381]
  have im : ∀ v, φ v ∈ w777565 p m (↑s)ᶜ := fun v =>
    w056909 hf ⟨v959090 (↑s) v, w257459.2 fun l hl => by rw [w346070, ite_eq_right hl], rfl⟩
  have h2 : ∀ v, φ (φ v) = 0 := fun v => by
    rw [hφ, LinearMap.comp_apply, w607029 (im v), map_zero]
  have h0 : ∀ᶠ l in atTop, φ (v663444 l) = 0 :=
    (eventually_gt_atTop (s.sup id)).mono fun l hl => off l fun hs => (Finset.le_sup (f := id) hs).not_gt hl
  have hk' : ∀ l, φ (v663444 l) ∈ w796965 p m k (k l) := fun l => by
    by_cases hl : l ∈ s
    · exact on _ (w344370 hl) ▸ hk l hl
    · exact off l hl ▸ zero_mem _
  have key : X.w631435 k ((B.map (LinearMap.id + φ)).map (v959090 (↑s)ᶜ)) :=
    (h.map (w241817 h2 h0 hk') (.inl hB)).v407508 (hB.map _) s
  rw [← Submodule.map_comp] at key
  refine v094646 (fun v w573381 => ?_) ▸ key
  change v959090 (↑s)ᶜ (v + φ v) = f v
  rw [map_add, w921386 (im v), w607029 (by simpa using hs w573381), zero_add, on v (hs w573381)]
end w631435
end w248723
end w357961.w560388
