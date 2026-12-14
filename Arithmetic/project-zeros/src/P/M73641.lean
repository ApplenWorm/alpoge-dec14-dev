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

theorem w257459 {S : Set ℕ} {v : w617383 p m} : v ∈ w777565 p m S ↔ ∀ l, l ∉ S → v l = 0 :=
  Finsupp.mem_supported' _ _

theorem w344370 {S : Set ℕ} {l : ℕ} (h : l ∈ S) : (v663444 l : w617383 p m) ∈ w777565 p m S :=
  Finsupp.single_mem_supported _ _ h

theorem w647857 {S T : Set ℕ} (h : S ⊆ T) : w777565 p m S ≤ w777565 p m T :=
  Finsupp.supported_mono h

theorem w056909 {S : Set ℕ} {f : w617383 p m →ₗ[ZMod (p ^ (m + 1))] w617383 p m} {N : w943200 p m}
    (h : ∀ l ∈ S, f (v663444 l) ∈ N) : (w777565 p m S).map f ≤ N := by
  rw [w777565, Finsupp.supported_eq_span_single, Submodule.map_span_le]
  exact fun _ ⟨l, hl, e⟩ => e ▸ h l hl

theorem v094646 {B : w943200 p m} {f g : w617383 p m →ₗ[ZMod (p ^ (m + 1))] w617383 p m}
    (h : ∀ v ∈ B, f v = g v) : B.map f = B.map g := by
  ext
  exact exists_congr fun y => and_congr_right fun hy => by rw [h y hy]

theorem w487359 {B : w943200 p m} (h : B.FG) : ∃ s : Finset ℕ, B ≤ w777565 p m s := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t.biUnion Finsupp.support, Submodule.span_le.2 fun v w573381 => w257459.2 fun l hl =>
    Finsupp.notMem_support_iff.1 fun h' => hl (Finset.mem_biUnion.2 ⟨v, w573381, h'⟩)⟩

theorem w053686 (s : Finset ℕ) (w : ℕ → ℤ) : ∃ k : ℕ →₀ ℤ, ∀ l ∈ s, k l = w l :=
  ⟨Finsupp.indicator s fun l _ => w l, fun _ hl => Finsupp.indicator_of_mem hl _⟩

def v959090 (S : Set ℕ) [DecidablePred (· ∈ S)] : w617383 p m →ₗ[ZMod (p ^ (m + 1))] w617383 p m where
  toFun := Finsupp.filter (· ∈ S)
  map_add' _ _ := Finsupp.filter_add
  map_smul' _ _ := Finsupp.filter_smul

theorem w346070 (S : Set ℕ) [DecidablePred (· ∈ S)] (v : w617383 p m) (l : ℕ) :
    v959090 S v l = if l ∈ S then v l else 0 := rfl

theorem w921386 {S : Set ℕ} [DecidablePred (· ∈ S)] {v : w617383 p m} (h : v ∈ w777565 p m S) :
    v959090 S v = v := by
  ext l
  rw [w346070]
  split_ifs with hl
  exacts [rfl, (w257459.1 h l hl).symm]

theorem w607029 {S : Set ℕ} [DecidablePred (· ∈ S)] {v : w617383 p m}
    (h : v ∈ w777565 p m Sᶜ) : v959090 S v = 0 := by
  ext l
  rw [w346070]
  split_ifs with hl
  exacts [w257459.1 h l (not_not.2 hl), rfl]

theorem w310035 (a : ℕ) (v : w617383 p m) (l : ℕ) : w314679 a v l = if l = a then 0 else v l := by
  rcases eq_or_ne l a with rfl | h
  · simp [w314679]
  · simp [w314679, Finsupp.single_apply, h, h.symm]

def w663158 (φ : w617383 p m →ₗ[ZMod (p ^ (m + 1))] w617383 p m) (h2 : ∀ v, φ (φ v) = 0)
    (h0 : ∀ᶠ l in atTop, φ (v663444 l) = 0) : w234091 p m :=
  ⟨{ LinearMap.id + φ with
      invFun := fun v => v - φ v
      left_inv := fun v => by simp [h2]
      right_inv := fun v => by simp [h2] },
    h0.mono fun l hl => by
      change v663444 l + φ (v663444 l) = v663444 l
      rw [hl, add_zero]⟩

theorem w241817 {φ : w617383 p m →ₗ[ZMod (p ^ (m + 1))] w617383 p m} (h2 : ∀ v, φ (φ v) = 0)
    (h0 : ∀ᶠ l in atTop, φ (v663444 l) = 0) {k : ℕ →₀ ℤ} (hk : ∀ l, φ (v663444 l) ∈ w796965 p m k (k l)) :
    w161170 (w663158 φ h2 h0) k k := fun c => by
  have hN : ∀ v ∈ w796965 p m k c, φ v ∈ w796965 p m k c := fun v w573381 =>
    w056909 (S := {l | k l = c}) (fun l hl => hl ▸ hk l) (Submodule.mem_map_of_mem w573381)
  refine w454582 fun v => ⟨fun h => ?_, fun h => add_mem h (hN v h)⟩
  change v + φ v ∈ _ at h
  simpa [h2] using sub_mem h (hN _ h)

variable [Fact p.Prime] {Ω : w322504.{0} (w702044 p)} {κ : ℝ} {X : w248723 m Ω κ}

theorem w474322 {N N' : w943200 p m} (h : N'.FG) (le : N ≤ N') : N.FG :=
  Submodule.FG.of_le h le

namespace w248723
namespace w631435
variable {k k' : ℕ →₀ ℤ} {B : w943200 p m}

theorem congr (hB : B.FG) (e : B ≤ w777565 p m {l | k l = k' l}) (h : X.w631435 k B) :
    X.w631435 k' B := by
  simpa using h.add (w043923 (.inl hB) (w417160 (c := 0) fun v w573381 =>
    w214036.2 fun l hl => w257459.1 (e w573381) l fun h' => hl (by simp [show k l = k' l from h']))
    : X.w631435 (k' - k) B)

theorem v407508 (hB : B.FG) (h : X.w631435 k B) (s : Finset ℕ) : X.w631435 k (B.map (v959090 (↑s)ᶜ)) := by
  induction s using Finset.induction_on with
  | empty =>
    convert h using 1
    rw [v094646 (g := LinearMap.id) fun v _ => by ext l; simp [w346070], Submodule.map_id]
  | insert a s ha ih =>
    convert (ih.proj (hB.map _) a).congr ((hB.map _).map _) ?_ using 1
    · rw [← Submodule.map_comp]
      refine v094646 fun v _ => ?_
      ext l
      by_cases hl : l = a <;> by_cases hs : l ∈ s <;> simp [w346070, w310035, hl, hs]
    · rintro _ ⟨v, -, rfl⟩
      refine w257459.2 fun l hl => ?_
      obtain rfl : l = a := by_contra fun hla => hl (Finsupp.erase_ne hla)
      simp [w310035]

theorem v036057 (hB : B.FG) (h : X.w631435 k B) (s : Finset ℕ) : X.w631435 k (B ⊓ w777565 p m (↑s)ᶜ) := by
  induction s using Finset.induction_on with
  | empty => simpa using h
  | insert a s ha ih =>
    have e : B ⊓ w777565 p m (↑(insert a s))ᶜ = B ⊓ w777565 p m (↑s)ᶜ ⊓ hyp 1 a := by
      ext v
      simp only [Submodule.mem_inf, w257459, w705900, Set.mem_compl_iff, not_not,
        Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe]
      exact ⟨fun ⟨w573381, h⟩ => ⟨⟨w573381, fun l hl => h l (.inr hl)⟩, h a (.inl rfl)⟩,
        fun ⟨⟨w573381, h⟩, ha⟩ => ⟨w573381, fun l hl => hl.elim (· ▸ ha) (h l)⟩⟩
    rw [e]
    refine (ih.v467638 (w474322 hB inf_le_left) a).congr
      (w474322 hB (inf_le_left.trans inf_le_left)) fun v w573381 => w257459.2 fun l hl => ?_
    obtain rfl : l = a := by_contra fun hla => hl (Finsupp.erase_ne hla)
    exact w705900.1 w573381.2

theorem w639897 (hB : B.FG) {s : Finset ℕ} (hs : B ≤ w777565 p m s)
    {f : w617383 p m →ₗ[ZMod (p ^ (m + 1))] w617383 p m} (hf : ∀ l ∈ s, f (v663444 l) ∈ w777565 p m (↑s)ᶜ)
    (hk : ∀ l ∈ s, f (v663444 l) ∈ w796965 p m k (k l)) (h : X.w631435 k B) : X.w631435 k (B.map f) := by
  have fs : ∀ {w : w617383 p m}, w ∈ w777565 p m s → f w ∈ w777565 p m (↑s)ᶜ := fun hw =>
    w056909 hf (Submodule.mem_map_of_mem hw)
  have w076561 : ∀ w : w617383 p m, v959090 (↑s) w ∈ w777565 p m s := fun w =>
    w257459.2 fun _ hl => if_neg hl
  have h2 : ∀ v, (f ∘ₗ v959090 (↑s)) ((f ∘ₗ v959090 (↑s)) v) = 0 := fun v => by
    simp only [LinearMap.comp_apply]
    rw [w607029 (fs (w076561 v)), map_zero]
  have h0 : ∀ᶠ l in atTop, (f ∘ₗ v959090 (↑s)) (v663444 l) = 0 :=
    (eventually_gt_atTop (s.sup id)).mono fun l hl => by
      rw [LinearMap.comp_apply, w607029 (w344370 (S := (↑s)ᶜ)
        fun h => (Finset.le_sup (f := id) h).not_gt hl), map_zero]
  have hg : w161170 (w663158 _ h2 h0) k k := w241817 h2 h0 fun l => by
    by_cases hl : l ∈ s
    · rw [LinearMap.comp_apply, w921386 (w344370 (S := ↑s) hl)]
      exact hk l hl
    · rw [LinearMap.comp_apply, w607029 (w344370 (S := (↑s)ᶜ) hl), map_zero]
      exact zero_mem _
  convert (h.map hg (.inl hB)).v407508 (hB.map _) s using 1
  rw [← Submodule.map_comp]
  refine v094646 fun v w573381 => ?_
  have hv' := hs w573381
  change f v = v959090 (↑s)ᶜ (v + (f ∘ₗ v959090 ↑s) v)
  rw [LinearMap.comp_apply, w921386 hv', map_add,
    w607029 (by rwa [compl_compl]), zero_add, w921386 (fs hv')]
end w631435
end w248723
end w357961.w560388
