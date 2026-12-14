module

public import P.M73641

@[expose] public section

open Filter Finsupp
noncomputable section
namespace w357961.w560388
open w903466 w357961.w080701
variable {p m : ℕ}

abbrev w876644 (p m : ℕ) (r : ℕ → ℕ) : w617383 p m →ₗ[ZMod (p ^ (m + 1))] w617383 p m := Finsupp.lmapDomain _ _ r

theorem w226364 (r : ℕ → ℕ) (l : ℕ) : w876644 p m r (v663444 l) = v663444 (r l) :=
  Finsupp.mapDomain_single

theorem w477203 (r r' : ℕ → ℕ) : w876644 p m r ∘ₗ w876644 p m r' = w876644 p m (r ∘ r') :=
  (Finsupp.lmapDomain_comp _ _ r' r).symm

theorem w081225 {r r' : ℕ → ℕ} (h : ∀ l, r (r' l) = l) :
    w876644 p m r ∘ₗ w876644 p m r' = LinearMap.id := by
  rw [w477203, show r ∘ r' = id from funext h]
  exact Finsupp.lmapDomain_id _ _

theorem w848297 {B : w943200 p m} {S T : Set ℕ} {r : ℕ → ℕ} (hB : B ≤ w777565 p m S)
    (h : ∀ l ∈ S, r l ∈ T) : B.map (w876644 p m r) ≤ w777565 p m T :=
  (Submodule.map_mono hB).trans (w056909 fun l hl => by rw [w226364]; exact w344370 (h l hl))

theorem w441866 (B : w943200 p m) : B ≤ w777565 p m Set.univ :=
  fun _ _ => w257459.2 fun _ h => (h trivial).elim

theorem w937666 {S T : Set ℕ} {v : w617383 p m} :
    v ∈ w777565 p m (S ∩ T) ↔ v ∈ w777565 p m S ∧ v ∈ w777565 p m T := by
  rw [w777565, Finsupp.supported_inter, Submodule.mem_inf]

private theorem w235465 {B : w943200 p m} {S T U : Set ℕ} (hS : B ≤ w777565 p m S) (hT : B ≤ w777565 p m T)
    (h : ∀ l, l ∈ S → l ∈ T → l ∈ U) : B ≤ w777565 p m U :=
  fun _ w573381 => w647857 (fun l hl => h l hl.1 hl.2) (w937666.2 ⟨hS w573381, hT w573381⟩)

def w420888 (f : w617383 p m →ₗ[ZMod (p ^ (m + 1))] w617383 p m) (w w' : ℕ → ℤ) : Prop :=
  ∀ l, f (v663444 l) ∈ w777565 p m {l' | w' l' = w l}

theorem w476728 {r : ℕ → ℕ} {w w' : ℕ → ℤ} (h : ∀ l, w' (r l) = w l) : w420888 (w876644 p m r) w w' :=
  fun l => by rw [w226364]; exact w344370 (h l)

theorem w420888.v121055 {f g : w617383 p m →ₗ[ZMod (p ^ (m + 1))] w617383 p m} {w w' : ℕ → ℤ} (hf : w420888 f w w')
    (hg : w420888 g w w') : w420888 (f - g) w w' :=
  fun l => by rw [LinearMap.sub_apply]; exact sub_mem (hf l) (hg l)

theorem w420888.smul {f : w617383 p m →ₗ[ZMod (p ^ (m + 1))] w617383 p m} {w w' : ℕ → ℤ} (hf : w420888 f w w')
    (c : ZMod (p ^ (m + 1))) : w420888 (c • f) w w' :=
  fun l => by rw [LinearMap.smul_apply]; exact Submodule.smul_mem _ c (hf l)

variable [Fact p.Prime] {Ω : w322504.{0} (w702044 p)} {κ : ℝ} {X : w248723 m Ω κ}

namespace w248723
variable (X) in
def w756613 (w : ℕ → ℤ) (B : w943200 p m) : Prop :=
  B.FG ∧ ∀ k : ℕ →₀ ℤ, B ≤ w777565 p m {l | k l = w l} → X.w631435 k B

namespace w756613
variable {w w' : ℕ → ℤ} {B B' : w943200 p m} {f : w617383 p m →ₗ[ZMod (p ^ (m + 1))] w617383 p m}

theorem v376620 {k : ℕ →₀ ℤ} (hB : B.FG) (e : B ≤ w777565 p m {l | k l = w l}) (h : X.w631435 k B) :
    X.w756613 w B :=
  ⟨hB, fun _ e' => h.congr hB <|
    w235465 e e' fun _ (h₁ : _ = _) (h₂ : _ = _) => h₁.trans h₂.symm⟩

private theorem w532083 (k : ℕ →₀ ℤ) (B : w943200 p m) : B ≤ w777565 p m {l | k l = k l} :=
  (w441866 B).trans (w647857 fun _ _ => rfl)

theorem w806026 {k : ℕ →₀ ℤ} (hB : B.FG) (h : X.w631435 k B) : X.w756613 k B := v376620 hB (w532083 k B) h

theorem w555182 {k : ℕ →₀ ℤ} (h : X.w756613 k B) : X.w631435 k B := h.2 k (w532083 k B)

theorem congr (h : X.w756613 w B) (e : B ≤ w777565 p m {l | w l = w' l}) : X.w756613 w' B :=
  ⟨h.1, fun _ e' => h.2 _ <|
    w235465 e' e fun _ (h₁ : _ = _) (h₂ : _ = _) => h₁.trans h₂.symm⟩

theorem w475112 (hB : B.FG) {c : ℤ} (e : B ≤ w777565 p m {l | w l = c}) : X.w756613 w B :=
  ⟨hB, fun k e' => w631435.w043923 (.inl hB) <| w417160 (c := c) <|
    w235465 (U := {l | k l = c}) e' e fun _ (h₁ : _ = _) (h₂ : _ = _) => h₁.trans h₂⟩

theorem v906890 : X.w756613 w ⊥ := w475112 Submodule.fg_bot (c := 0) bot_le

theorem add (h : X.w756613 w B) (h' : X.w756613 w' B) : X.w756613 (w + w') B := by
  refine ⟨h.1, fun k w568829 => ?_⟩
  obtain ⟨s, hs⟩ := w487359 h.1
  obtain ⟨k₁, hk₁⟩ := w053686 s w
  have h₂ := h'.2 (k - k₁) <| w235465 hs w568829 fun l hl (e : k l = (w + w') l) => by
    simp [hk₁ l hl, e]
  simpa using (h.2 k₁ (hs.trans (w647857 hk₁))).add h₂

theorem v036057 (h : X.w756613 w B) (T : Set ℕ) : X.w756613 w (B ⊓ w777565 p m T) := by
  classical
  refine ⟨w474322 h.1 inf_le_left, fun k w568829 => ?_⟩
  obtain ⟨s, hs⟩ := w487359 h.1
  obtain ⟨k₁, hk₁⟩ := w053686 s w
  have hc := (h.2 k₁ (hs.trans (w647857 hk₁))).v036057 h.1 (s.filter (· ∉ T))
  have e : B ⊓ w777565 p m (↑(s.filter (· ∉ T)))ᶜ = B ⊓ w777565 p m T := by
    ext v
    simp only [Submodule.mem_inf, and_congr_right_iff, w257459]
    refine fun w573381 => ⟨fun H l hl => ?_, fun H l hl => H l fun hT => hl fun hF =>
      (Finset.mem_filter.1 hF).2 hT⟩
    by_cases hls : l ∈ s
    · exact H l fun hc => hc (Finset.mem_filter.2 ⟨hls, hl⟩)
    · exact w257459.1 (hs w573381) l hls
  rw [e] at hc
  exact hc.congr (w474322 h.1 inf_le_left) <| w235465 (inf_le_left.trans hs) w568829
    fun l hl (e : k l = w l) => (hk₁ l hl).trans e.symm

theorem w494352 (h : X.w756613 w B) {s t : Finset ℕ} (hs : B ≤ w777565 p m s) (d : Disjoint s t)
    (hf : ∀ l ∈ s, f (v663444 l) ∈ w777565 p m (t ∩ {l' | w' l' = w l})) : X.w756613 w' (B.map f) := by
  classical
  obtain ⟨k, hk⟩ := w053686 (s ∪ t) fun l => if l ∈ s then w l else w' l
  have w099518 : ∀ l ∈ s, k l = w l := fun l hl => by simp [hk l (Finset.mem_union_left t hl), hl]
  have w666504 : ∀ l ∈ t, k l = w' l := fun l hl => by
    simp [hk l (Finset.mem_union_right s hl), Finset.disjoint_right.1 d hl]
  have hft : ∀ l ∈ s, f (v663444 l) ∈ w777565 p m t := fun l hl => w647857 Set.inter_subset_left (hf l hl)
  refine v376620 (h.1.map f) ((Submodule.map_mono hs).trans (w056909 fun l hl =>
    w647857 w666504 (hft l hl))) (w631435.w639897 h.1 hs
    (fun l hl => w647857 (Finset.disjoint_right.1 d) (hft l hl))
    (fun l hl => w647857 (fun x (hx : x ∈ (↑t : Set ℕ) ∩ {l' | w' l' = w l}) =>
      show k x = k l from (w666504 x hx.1).trans ((hx.2 : w' x = w l).trans (w099518 l hl).symm)) (hf l hl))
    (h.2 k (hs.trans (w647857 w099518))))

theorem map (h : X.w756613 w B) (hf : w420888 f w w') : X.w756613 w' (B.map f) := by
  obtain ⟨s, hs⟩ := w487359 h.1
  set T := s.biUnion fun l => (f (v663444 l)).support
  set N := (s ∪ T).sup id + 1
  have lt : ∀ x ∈ s ∪ T, x < N := fun x hx => Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)
  have h₁ := h.w494352 (f := w876644 p m (· + N)) (w' := fun l => w (l - N)) (t := s.image (· + N)) hs
    (Finset.disjoint_left.2 fun x hx hx' => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx'
      have := lt _ (Finset.mem_union_left T hx); omega)
    fun l hl => by
      rw [w226364]
      exact w344370 ⟨Finset.mem_image_of_mem _ hl, by simp⟩
  have h₂ := h₁.w494352 (f := f ∘ₗ w876644 p m (· - N)) (w' := w') (s := s.image (· + N)) (t := T)
    (w848297 hs fun l hl => Finset.mem_image_of_mem _ hl)
    (Finset.disjoint_left.2 fun x hx w254762 => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      have := lt _ (Finset.mem_union_right s w254762); omega)
    fun l hl => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hl
      rw [LinearMap.comp_apply, w226364, Nat.add_sub_cancel]
      exact w937666.2 ⟨(Finsupp.mem_supported _ _).2 fun x hx =>
        Finset.mem_biUnion.2 ⟨y, hy, hx⟩, hf y⟩
  rwa [← Submodule.map_comp, LinearMap.comp_assoc,
    w081225 (r := (· - N)) (r' := (· + N)) fun l => Nat.add_sub_cancel l N,
    LinearMap.comp_id] at h₂

theorem v479243 (h : X.w756613 w B) (h' : X.w756613 w B') : X.w756613 w (B ⊔ B') := by
  have g₀ := h.map (w476728 (r := (2 * ·)) (w' := fun l => w (l / 2)) fun l =>
    congrArg w (by omega))
  have g₁ := h'.map (w476728 (r := (2 * · + 1)) (w' := fun l => w (l / 2)) fun l =>
    congrArg w (by omega))
  have d : Disjoint (B.map (w876644 p m (2 * ·))) (B'.map (w876644 p m (2 * · + 1))) :=
    (Finsupp.disjoint_supported_supported ((Set.disjoint_left (s := Set.range (2 * ·))
      (t := Set.range (2 * · + 1))).2 fun _ ⟨i, hi⟩ ⟨j, hj⟩ => by dsimp only at hi hj; omega)).mono
      (w848297 (w441866 B) fun l _ => Set.mem_range_self l)
      (w848297 (w441866 B') fun l _ => Set.mem_range_self l)
  have g : X.w756613 (fun l => w (l / 2)) (B.map (w876644 p m (2 * ·)) ⊔ B'.map (w876644 p m (2 * · + 1))) :=
    ⟨g₀.1.sup g₁.1, fun k w568829 => (g₀.2 k (le_sup_left.trans w568829)).v479243 (.inl g₀.1) (.inl g₁.1) d
      (g₁.2 k (le_sup_right.trans w568829))⟩
  have := g.map (f := w876644 p m (· / 2)) (w' := w) (w476728 fun _ => rfl)
  rwa [Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp,
    w081225 (r := (· / 2)) (r' := (2 * ·)) fun _ => by omega,
    w081225 (r := (· / 2)) (r' := (2 * · + 1)) fun _ => by omega,
    Submodule.map_id, Submodule.map_id] at this

theorem w254134 (s : Finset ℕ) : X.w756613 w (w777565 p m s) := by
  induction s using Finset.induction_on with
  | empty => simpa [w777565] using (v906890 : X.w756613 w ⊥)
  | insert a s _ ih =>
    rw [w777565, Finset.coe_insert, Finsupp.supported_eq_span_single, Set.image_insert_eq,
      Submodule.span_insert, ← Finsupp.supported_eq_span_single]
    exact (w475112 (Submodule.fg_span_singleton _) (c := w a)
      ((Submodule.span_singleton_le_iff_mem _ _).2 (w344370 rfl))).v479243 ih
end w756613
end w248723
end w357961.w560388
