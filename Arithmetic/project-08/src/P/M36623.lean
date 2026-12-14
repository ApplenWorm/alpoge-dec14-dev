module

public import P.M73641

@[expose] public section

open Filter Finsupp
noncomputable section
namespace w357961.w560388
open w903466 w357961.w080701
variable {p m : ℕ}

abbrev w876644 (p m : ℕ) (r : ℕ → ℕ) : w617383 p m →ₗ[ZMod (p ^ (m + 1))] w617383 p m := Finsupp.lmapDomain _ _ r

theorem w226364 (r : ℕ → ℕ) (l : ℕ) : w876644 p m r (v663444 l) = v663444 (r l) := Finsupp.mapDomain_single

theorem w477203 (r r' : ℕ → ℕ) : w876644 p m r ∘ₗ w876644 p m r' = w876644 p m (r ∘ r') := (Finsupp.lmapDomain_comp _ _ _ _).symm

theorem w081225 {r r' : ℕ → ℕ} (h : ∀ l, r (r' l) = l) : w876644 p m r ∘ₗ w876644 p m r' = LinearMap.id := by
  rw [w477203, show r ∘ r' = id from funext h, w876644, Finsupp.lmapDomain_id]

theorem w848297 {B : w943200 p m} {S T : Set ℕ} {r : ℕ → ℕ} (hB : B ≤ w777565 p m S) (h : ∀ l ∈ S, r l ∈ T) :
    B.map (w876644 p m r) ≤ w777565 p m T :=
  (Submodule.map_mono hB).trans (w056909 fun l hl => w226364 r l ▸ w344370 (h l hl))

theorem w441866 (B : w943200 p m) : B ≤ w777565 p m Set.univ := fun _ _ => w257459.2 fun _ h => absurd trivial h

theorem w937666 {S T : Set ℕ} {v : w617383 p m} : v ∈ w777565 p m (S ∩ T) ↔ v ∈ w777565 p m S ∧ v ∈ w777565 p m T := by
  rw [w777565, Finsupp.supported_inter, Submodule.mem_inf]

def w420888 (f : w617383 p m →ₗ[ZMod (p ^ (m + 1))] w617383 p m) (w w' : ℕ → ℤ) : Prop :=
  ∀ l, f (v663444 l) ∈ w777565 p m {l' | w' l' = w l}

theorem w476728 {r : ℕ → ℕ} {w w' : ℕ → ℤ} (h : ∀ l, w' (r l) = w l) : w420888 (w876644 p m r) w w' :=
  fun l => w226364 (p := p) (m := m) r l ▸ w344370 (h l)

theorem w420888.v121055 {f g : w617383 p m →ₗ[ZMod (p ^ (m + 1))] w617383 p m} {w w' : ℕ → ℤ} (hf : w420888 f w w') (hg : w420888 g w w') :
    w420888 (f - g) w w' := fun l => sub_mem (hf l) (hg l)

theorem w420888.smul {f : w617383 p m →ₗ[ZMod (p ^ (m + 1))] w617383 p m} {w w' : ℕ → ℤ} (hf : w420888 f w w')
    (c : ZMod (p ^ (m + 1))) : w420888 (c • f) w w' := fun l => Submodule.smul_mem _ c (hf l)

variable [Fact p.Prime] {Ω : w322504.{0} (w702044 p)} {κ : ℝ} {X : w248723 m Ω κ}

namespace w248723
variable (X) in
def w756613 (w : ℕ → ℤ) (B : w943200 p m) : Prop :=
  B.FG ∧ ∀ k : ℕ →₀ ℤ, B ≤ w777565 p m {l | k l = w l} → X.w631435 k B

namespace w756613
variable {w w' : ℕ → ℤ} {B B' : w943200 p m} {f : w617383 p m →ₗ[ZMod (p ^ (m + 1))] w617383 p m}

theorem v376620 {k : ℕ →₀ ℤ} (hB : B.FG) (e : B ≤ w777565 p m {l | k l = w l}) (h : X.w631435 k B) : X.w756613 w B :=
  ⟨hB, fun _ e' => h.congr hB fun _ w573381 =>
    w647857 (fun _ hl => hl.1.trans hl.2.symm) (w937666.2 ⟨e w573381, e' w573381⟩)⟩

theorem w806026 {k : ℕ →₀ ℤ} (hB : B.FG) (h : X.w631435 k B) : X.w756613 k B :=
  v376620 hB (fun _ _ => w257459.2 fun _ hl => absurd rfl hl) h

theorem w555182 {k : ℕ →₀ ℤ} (h : X.w756613 k B) : X.w631435 k B := h.2 k fun _ _ => w257459.2 fun _ hl => absurd rfl hl

theorem congr (h : X.w756613 w B) (e : B ≤ w777565 p m {l | w l = w' l}) : X.w756613 w' B :=
  ⟨h.1, fun k e' => h.2 k fun _ w573381 =>
    w647857 (fun _ hl => hl.1.trans hl.2.symm) (w937666.2 ⟨e' w573381, e w573381⟩)⟩

theorem w475112 (hB : B.FG) {c : ℤ} (e : B ≤ w777565 p m {l | w l = c}) : X.w756613 w B :=
  ⟨hB, fun _ e' => .w043923 (.inl hB) <| w417160 (c := c) fun _ w573381 =>
    w647857 (fun _ hl => hl.1.trans hl.2) (w937666.2 ⟨e' w573381, e w573381⟩)⟩

theorem v906890 : X.w756613 w ⊥ := w475112 Submodule.fg_bot (c := 0) bot_le

theorem add (h : X.w756613 w B) (h' : X.w756613 w' B) : X.w756613 (w + w') B := by
  obtain ⟨s, hs⟩ := w487359 h.1
  obtain ⟨k, hk⟩ := w053686 s w
  obtain ⟨k', hk'⟩ := w053686 s w'
  refine v376620 h.1 (hs.trans (w647857 fun l hl => ?_))
    ((h.2 k (hs.trans (w647857 hk))).add (h'.2 k' (hs.trans (w647857 hk'))))
  exact congrArg₂ (· + ·) (hk l hl) (hk' l hl)

theorem v036057 (h : X.w756613 w B) (T : Set ℕ) : X.w756613 w (B ⊓ w777565 p m T) := by
  classical
  obtain ⟨s, hs⟩ := w487359 h.1
  obtain ⟨k, hk⟩ := w053686 s w
  have e : B ⊓ w777565 p m (↑(s.filter (· ∉ T)))ᶜ = B ⊓ w777565 p m T := by
    refine le_antisymm (fun v w573381 => ⟨w573381.1, ?_⟩) (inf_le_inf_left _ (w647857 fun l hl => by simp [hl]))
    refine w647857 (fun l hl => ?_) (w937666.2 ⟨hs w573381.1, w573381.2⟩)
    by_contra hT
    exact hl.2 (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hl.1, hT⟩))
  exact v376620 (w474322 h.1 inf_le_left) (inf_le_left.trans (hs.trans (w647857 hk)))
    (e ▸ (h.2 k (hs.trans (w647857 hk))).v036057 h.1 _)

theorem w639897 (h : X.w756613 w B) {s t : Finset ℕ} (hs : B ≤ w777565 p m s) (d : Disjoint s t)
    (hf : ∀ l ∈ s, f (v663444 l) ∈ w777565 p m (t ∩ {l' | w l' = w l})) : X.w756613 w (B.map f) := by
  obtain ⟨k, hk⟩ := w053686 (s ∪ t) w
  have w099518 : ∀ l ∈ s, k l = w l := fun l hl => hk l (Finset.mem_union_left _ hl)
  have w666504 : ∀ l ∈ t, k l = w l := fun l hl => hk l (Finset.mem_union_right _ hl)
  refine v376620 (h.1.map f) ((Submodule.map_mono hs).trans (w056909 fun l hl => ?_))
    (w631435.w639897 h.1 hs (fun l hl => ?_) (fun l hl => ?_) (h.2 k (hs.trans (w647857 w099518))))
  · exact w647857 (fun l' hl' => w666504 l' hl'.1) (hf l hl)
  · exact w647857 (fun l' hl' => Finset.disjoint_right.1 d hl'.1) (hf l hl)
  · exact w647857 (fun l' hl' => (w666504 l' hl'.1).trans (hl'.2.trans (w099518 l hl).symm)) (hf l hl)

theorem w494352 (h : X.w756613 w B) {s t : Finset ℕ} (hs : B ≤ w777565 p m s) (d : Disjoint s t)
    (hf : ∀ l ∈ s, f (v663444 l) ∈ w777565 p m (t ∩ {l' | w' l' = w l})) : X.w756613 w' (B.map f) := by
  have h₁ : X.w756613 (fun l => if l ∈ s then w l else w' l) B :=
    h.congr (hs.trans (w647857 fun l (hl : l ∈ s) => (ite_eq_left hl).symm))
  have off : ∀ l ∈ t, (if l ∈ s then w l else w' l) = w' l := fun l hl => ite_eq_right (Finset.disjoint_right.1 d hl)
  refine (h₁.w639897 hs d fun l hl => w647857 ?_ (hf l hl)).congr ?_
  · exact fun l' hl' => ⟨hl'.1, (off l' hl'.1).trans (hl'.2.trans (ite_eq_left hl).symm)⟩
  · exact (Submodule.map_mono hs).trans (w056909 fun l hl => w647857 (fun l' hl' => off l' hl'.1) (hf l hl))

theorem map (h : X.w756613 w B) (hf : w420888 f w w') : X.w756613 w' (B.map f) := by
  obtain ⟨s, hs⟩ := w487359 h.1
  set t := s.biUnion fun l => (f (v663444 l)).support
  set N := (s ∪ t).sup id + 1
  have lt : ∀ l ∈ s ∪ t, l < N := fun l hl => Nat.lt_succ_of_le (Finset.le_sup (f := id) hl)
  have d : ∀ u ⊆ s ∪ t, Disjoint u (s.image (· + N)) := fun u hu => Finset.disjoint_left.2 fun l hl hl' => by
    obtain ⟨l', -, rfl⟩ := Finset.mem_image.1 hl'
    exact absurd (lt _ (hu hl)) (by omega)
  have h₁ : X.w756613 (fun l => w (l - N)) (B.map (w876644 p m (· + N))) :=
    h.w494352 hs (d s Finset.subset_union_left) fun l hl => w226364 (p := p) (m := m) (· + N) l ▸
      w344370 ⟨Finset.mem_image_of_mem _ hl, by simp⟩
  have h₂ : X.w756613 w' ((B.map (w876644 p m (· + N))).map (f ∘ₗ w876644 p m (· - N))) := by
    refine h₁.w494352 (s := s.image (· + N)) (w848297 hs fun l hl => Finset.mem_image_of_mem (· + N) hl)
      (d t Finset.subset_union_right).symm fun l hl => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hl
    rw [LinearMap.comp_apply, w226364, Nat.add_sub_cancel]
    exact w937666.2 ⟨(Finsupp.mem_supported _ _).2
      (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem (fun l => (f (v663444 l)).support) ha)), hf a⟩
  rwa [← Submodule.map_comp, LinearMap.comp_assoc, w081225 (fun l => Nat.add_sub_cancel l N),
    LinearMap.comp_id] at h₂

theorem v001088 (h : X.w756613 w B) (h' : X.w756613 w B') (d : Disjoint B B') : X.w756613 w (B ⊔ B') :=
  ⟨h.1.sup h'.1, fun k e => w631435.v479243 (.inl h.1) (.inl h'.1) d (h.2 k (le_sup_left.trans e))
    (h'.2 k (le_sup_right.trans e))⟩

theorem v479243 (h : X.w756613 w B) (h' : X.w756613 w B') : X.w756613 w (B ⊔ B') := by
  have e₀ : ∀ l, 2 * l / 2 = l := fun l => by omega
  have e₁ : ∀ l, (2 * l + 1) / 2 = l := fun l => by omega
  have h₀ : X.w756613 (fun l => w (l / 2)) (B.map (w876644 p m (2 * ·))) := h.map (w476728 fun l => by rw [e₀])
  have h₁ : X.w756613 (fun l => w (l / 2)) (B'.map (w876644 p m (2 * · + 1))) := h'.map (w476728 fun l => by rw [e₁])
  have d : Disjoint (B.map (w876644 p m (2 * ·))) (B'.map (w876644 p m (2 * · + 1))) :=
    (Finsupp.disjoint_supported_supported (s := {l | l % 2 = 0}) (t := {l | l % 2 = 1})
      (Set.disjoint_left.2 fun l (a : l % 2 = 0) (b : l % 2 = 1) => by omega)).mono
      (w848297 (w441866 B) fun l _ => show 2 * l % 2 = 0 by omega)
      (w848297 (w441866 B') fun l _ => show (2 * l + 1) % 2 = 1 by omega)
  have key := (h₀.v001088 h₁ d).map (w' := w) (w476728 (r := (· / 2)) fun _ => rfl)
  rwa [Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp, w081225 e₀, w081225 e₁,
    Submodule.map_id, Submodule.map_id] at key

theorem w254134 (s : Finset ℕ) : X.w756613 w (w777565 p m s) := by
  induction s using Finset.induction_on with
  | empty => simpa [w777565] using v906890
  | insert a s _ ih =>
    have e : w777565 p m (insert a s : Finset ℕ) = v657442 (v663444 a) ⊔ w777565 p m s := by
      rw [w777565, w777565, Finset.coe_insert, Finsupp.supported_eq_span_single, Finsupp.supported_eq_span_single,
        Set.image_insert_eq, Submodule.span_insert]
    rw [e]
    exact (w475112 (Submodule.fg_span_singleton _) (c := w a)
      ((Submodule.span_singleton_le_iff_mem _ _).2 (w344370 rfl))).v479243 ih
end w756613
end w248723
end w357961.w560388
