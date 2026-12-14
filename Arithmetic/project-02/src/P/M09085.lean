module
public import P.M69194

@[expose] public section

noncomputable section

namespace w439130.w250134

open w563048.V w655421 IntermediateField Module Polynomial

variable {k L w091031 w084172 : Type} [Field k] [Field L] [Algebra k L] [Field w091031] [Field w084172] [Algebra w091031 w084172]

section Construction

variable {A : Subring L} (ρ : A →+* w084172)

def w016509 : Subring L where
  carrier := {f | ∃ b : A, ρ b ≠ 0 ∧ f * b ∈ A}
  mul_mem' := by
    rintro f g ⟨b, hb, hfb⟩ ⟨c, hc, w783857⟩
    refine ⟨b * c, by rw [map_mul]; exact mul_ne_zero hb hc, ?_⟩
    have e : f * g * ((b * c : A) : L) = (f * b) * (g * c) := by push_cast; ring
    rw [e]
    exact mul_mem hfb w783857
  one_mem' := ⟨1, by simp, by simp⟩
  add_mem' := by
    rintro f g ⟨b, hb, hfb⟩ ⟨c, hc, w783857⟩
    refine ⟨b * c, by rw [map_mul]; exact mul_ne_zero hb hc, ?_⟩
    have e : (f + g) * ((b * c : A) : L) = (f * b) * c + (g * c) * b := by push_cast; ring
    rw [e]
    exact add_mem (mul_mem hfb c.2) (mul_mem w783857 b.2)
  zero_mem' := ⟨1, by simp, by simp⟩
  neg_mem' := by
    rintro f ⟨b, hb, hfb⟩
    exact ⟨b, hb, by rw [neg_mul]; exact neg_mem hfb⟩

theorem w614740 {f : L} : f ∈ w016509 ρ ↔ ∃ b : A, ρ b ≠ 0 ∧ f * b ∈ A :=
  Iff.rfl

def w546540 (f : w016509 ρ) : w084172 :=
  ρ ⟨f * (w614740 ρ |>.1 f.2).choose, (w614740 ρ |>.1 f.2).choose_spec.2⟩ /
    ρ (w614740 ρ |>.1 f.2).choose

theorem w922846 (f : w016509 ρ) (b : A) (hb : ρ b ≠ 0) (h : (f : L) * b ∈ A) :
    w546540 ρ f = ρ ⟨f * b, h⟩ / ρ b := by
  obtain ⟨hb₀, h₀⟩ := (w614740 ρ |>.1 f.2).choose_spec
  set b₀ := (w614740 ρ |>.1 f.2).choose
  have e : (⟨f * b₀, h₀⟩ : A) * b = ⟨f * b, h⟩ * b₀ := Subtype.ext (by push_cast; ring)
  have e' := congrArg ρ e
  rw [map_mul, map_mul] at e'
  rw [w546540, div_eq_div_iff hb₀ hb, e']

def w895862 : w016509 ρ →+* w084172 where
  toFun := w546540 ρ
  map_one' := by
    rw [w922846 ρ 1 1 (by simp) (by simp)]
    have e : (⟨((1 : w016509 ρ) : L) * ((1 : A) : L), by simp⟩ : A) = 1 := Subtype.ext (by simp)
    rw [e, map_one, div_one]
  map_mul' := by
    intro f g
    obtain ⟨b, hb, hfb⟩ := (w614740 ρ).1 f.2
    obtain ⟨c, hc, w783857⟩ := (w614740 ρ).1 g.2
    have hbc : ρ (b * c) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hc
    have e : ((f * g : w016509 ρ) : L) * ((b * c : A) : L) = (f * b) * (g * c) := by
      push_cast; ring
    have hm : ((f * g : w016509 ρ) : L) * ((b * c : A) : L) ∈ A := e ▸ mul_mem hfb w783857
    rw [w922846 ρ _ _ hbc hm, w922846 ρ f b hb hfb, w922846 ρ g c hc w783857,
      show (⟨_, hm⟩ : A) = ⟨_, hfb⟩ * ⟨_, w783857⟩ from Subtype.ext e, map_mul, map_mul, mul_div_mul_comm]
  map_zero' := by
    rw [w922846 ρ 0 1 (by simp) (by simp)]
    have e : (⟨((0 : w016509 ρ) : L) * ((1 : A) : L), by simp⟩ : A) = 0 := Subtype.ext (by simp)
    rw [e, map_zero, zero_div]
  map_add' := by
    intro f g
    obtain ⟨b, hb, hfb⟩ := (w614740 ρ).1 f.2
    obtain ⟨c, hc, w783857⟩ := (w614740 ρ).1 g.2
    have hbc : ρ (b * c) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hc
    have e : ((f + g : w016509 ρ) : L) * ((b * c : A) : L) = (f * b) * c + b * (g * c) := by
      push_cast; ring
    have hm : ((f + g : w016509 ρ) : L) * ((b * c : A) : L) ∈ A :=
      e ▸ add_mem (mul_mem hfb c.2) (mul_mem b.2 w783857)
    rw [w922846 ρ _ _ hbc hm, w922846 ρ f b hb hfb, w922846 ρ g c hc w783857,
      show (⟨_, hm⟩ : A) = ⟨_, hfb⟩ * c + b * ⟨_, w783857⟩ from Subtype.ext e, map_add, map_mul, map_mul,
      map_mul, div_add_div _ _ hb hc]

end Construction

theorem w176335 (V : ValuationSubring k) (r : V →+* w091031) (hr : Function.Surjective r)
    (hr₀ : ∀ a : V, r a = 0 ↔ V.valuation (a : k) < 1) (A : Subring L) (ρ : A →+* w084172)
    (w320070 : ∀ a : V, algebraMap k L a ∈ A) (hρ : ∀ a : V, ρ ⟨algebraMap k L a, w320070 a⟩ = algebraMap w091031 w084172 (r a))
    (hL : ∀ f : L, f ≠ 0 → ∃ (c : k) (a b : A), ρ a ≠ 0 ∧ ρ b ≠ 0 ∧ f = algebraMap k L c * a / b)
    (w836084 : ∀ g : w084172, ∃ a b : A, ρ b ≠ 0 ∧ g = ρ a / ρ b) :
    ∃ R : v760493 k L w091031 w084172, R.w946951 = V ∧ (∀ a : V, R.w593247 a = r a) ∧
      ∀ a : A, (a : L) ∈ R.W ∧ R.v711957 a = ρ a := by
  classical
  have w385314 : ∀ {b : A}, ρ b ≠ 0 → (b : L) ≠ 0 := fun {b} hb h => hb (by
    rw [show b = 0 from Subtype.ext h, map_zero])
  let W : ValuationSubring L :=
    { toSubring := w016509 ρ
      mem_or_inv_mem' := by
        intro f
        by_cases hf : f = 0
        · left
          rw [hf]
          exact (w016509 ρ).zero_mem
        obtain ⟨c, a, b, ha, hb, rfl⟩ := hL f hf
        have hc0 : c ≠ 0 := by rintro rfl; simp at hf
        rcases V.mem_or_inv_mem c with hc | hc
        · left
          refine ⟨b, hb, ?_⟩
          have e : algebraMap k L c * a / b * b = algebraMap k L ((⟨c, hc⟩ : V) : k) * a := by
            rw [div_mul_cancel₀ _ (w385314 hb)]
          rw [e]
          exact mul_mem (w320070 _) a.2
        · right
          refine ⟨a, ha, ?_⟩
          have e : (algebraMap k L c * a / b)⁻¹ * a = algebraMap k L ((⟨c⁻¹, hc⟩ : V) : k) * b := by
            have := w385314 ha
            have : algebraMap k L c ≠ 0 := (_root_.map_ne_zero _).2 hc0
            simp only [map_inv₀]
            field_simp
          rw [e]
          exact mul_mem (w320070 _) b.2 }
  have w526719 : ∀ {f : L}, f ∈ W ↔ ∃ b : A, ρ b ≠ 0 ∧ f * b ∈ A := Iff.rfl
  have w284395 : W.comap (algebraMap k L) = V := by
    ext c
    rw [ValuationSubring.mem_comap]
    constructor
    · rintro ⟨b, hb, hcb⟩
      by_contra hc
      have hc0 : c ≠ 0 := by rintro rfl; exact hc (zero_mem V)
      have hci : c⁻¹ ∈ V := (V.mem_or_inv_mem c).resolve_left hc
      have hr0 : r ⟨c⁻¹, hci⟩ = 0 := (hr₀ _).2 ((V.valuation.one_lt_val_iff hc0).1
        (lt_of_not_ge (fun h => hc ((V.valuation_le_one_iff c).1 h))))
      apply hb
      have e : b = (⟨algebraMap k L ((⟨c⁻¹, hci⟩ : V) : k), w320070 _⟩ : A) * ⟨_, hcb⟩ := Subtype.ext (by
        have : algebraMap k L c ≠ 0 := (_root_.map_ne_zero _).2 hc0
        simp only [Subring.coe_mul, map_inv₀]
        field_simp)
      rw [e, map_mul, hρ, hr0, map_zero, zero_mul]
    · intro hc
      exact ⟨1, by simp, by simpa using w320070 ⟨c, hc⟩⟩
  have w854115 : ∀ (a : A) (h : (a : L) ∈ W), w895862 ρ ⟨a, h⟩ = ρ a := by
    intro a h
    change w546540 ρ ⟨a, h⟩ = ρ a
    rw [w922846 ρ _ 1 (by simp) (by simp), map_one, div_one]
    congr 1
    exact Subtype.ext (by simp)
  let R : v760493 k L w091031 w084172 :=
    { W := W
      w422597 := w895862 ρ
      w978319 := r.comp (ValuationSubring.inclusion _ _ w284395.le)
      w103644 := by
        intro g
        obtain ⟨a, b, hb, rfl⟩ := w836084 g
        have hm : (a : L) / b * b ∈ A := by rw [div_mul_cancel₀ _ (w385314 hb)]; exact a.2
        refine ⟨⟨(a : L) / b, b, hb, hm⟩, ?_⟩
        change w546540 ρ ⟨(a : L) / b, b, hb, hm⟩ = _
        rw [w922846 ρ _ b hb hm]
        congr 2
        exact Subtype.ext (div_mul_cancel₀ _ (w385314 hb))
      w096785 := by
        intro f
        rw [← ValuationSubring.valuation_lt_one_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        constructor
        · intro h hu
          exact (hu.map (w895862 ρ)).ne_zero h
        · intro hu
          by_contra h
          obtain ⟨b, hb, hfb⟩ := (w526719).1 f.2
          change w546540 ρ f ≠ 0 at h
          rw [w922846 ρ f b hb hfb] at h
          have ha : ρ ⟨_, hfb⟩ ≠ 0 := fun h' => h (by rw [h', zero_div])
          have w029106 : (f : L) ≠ 0 := fun h' => ha (by
            rw [show (⟨_, hfb⟩ : A) = 0 from Subtype.ext (by simp [h']), map_zero])
          have hinv : (f : L)⁻¹ ∈ W := ⟨⟨_, hfb⟩, ha, by
            rw [show (f : L)⁻¹ * (((⟨_, hfb⟩ : A)) : L) = b by
              simp only; rw [← mul_assoc, inv_mul_cancel₀ w029106, one_mul]]
            exact b.2⟩
          exact hu (isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ w029106)⟩)
      w465100 := by
        intro y
        obtain ⟨x, rfl⟩ := hr y
        exact ⟨⟨x, w284395.ge x.2⟩, rfl⟩
      w078830 := by
        intro a
        change w895862 ρ ⟨_, _⟩ = algebraMap w091031 w084172 (r ⟨a, _⟩)
        rw [← hρ ⟨a, w284395.le a.2⟩]
        exact w854115 ⟨_, w320070 ⟨a, w284395.le a.2⟩⟩ _ }
  refine ⟨R, w284395, fun a => ?_, fun a => ?_⟩
  · have h : (a : k) ∈ R.w946951 := w284395.ge a.2
    exact v760493.w203673 (R := R) ⟨(a : k), h⟩
  · have h : (a : L) ∈ R.W := ⟨1, by simp, by simp⟩
    refine ⟨h, ?_⟩
    rw [show (a : L) = ((⟨a, h⟩ : R.W) : L) from rfl, v760493.w508530]
    exact w854115 a h

end w439130.w250134
