module
public import P.M45971

@[expose] public section

noncomputable section
open scoped BigOperators
namespace w883580.Field.w892557
open w357961 w080701 w883580.Field

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

namespace w944469

theorem w577046 (b : Module.Basis D ℤ O) {q : ℕ} (y : w778835 D q) (j : D) :
    b.repr (w136914 b y) j = ((y j).val : ℤ) := by
  unfold w136914
  rw [b.repr_sum_self]

theorem w017388 (b : Module.Basis D ℤ O) (q : ℕ) (t : O) (j : D) :
    b.repr ((q : O) * t) j = (q : ℤ) * b.repr t j := by
  have h : (q : O) * t = (q : ℤ) • t := by rw [zsmul_eq_mul]; push_cast; rfl
  rw [h, map_zsmul, Finsupp.smul_apply, smul_eq_mul]

theorem w575385 (b : Module.Basis D ℤ O) (q : ℕ) (t t' : O) :
    w909024 b q (t + t') = w909024 b q t + w909024 b q t' := by
  funext j; simp [w909024]

theorem w216449 (b : Module.Basis D ℤ O) (q : ℕ) (t t' : O) :
    w909024 b q (t - t') = w909024 b q t - w909024 b q t' := by
  funext j; simp [w909024]

theorem w350701 (b : Module.Basis D ℤ O) (q : ℕ) (t : O) : w909024 b q ((q : O) * t) = 0 := by
  funext j; simp [w909024, w017388]

theorem w830384 (b : Module.Basis D ℤ O) (q : ℕ) (t : O) :
    w909024 b q t = 0 ↔ ∃ e : O, t = (q : O) * e := by
  constructor
  · intro h
    have hd : ∀ j, (q : ℤ) ∣ b.repr t j := fun j =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by simpa [w909024] using congrFun h j)
    refine ⟨∑ j, (b.repr t j / q) • b j, ?_⟩
    apply b.repr.injective
    ext j
    rw [w017388, b.repr_sum_self, Int.mul_ediv_cancel' (hd j)]
  · rintro ⟨e, rfl⟩
    exact w350701 b q e

theorem w916472 (b : Module.Basis D ℤ O) (q : ℕ) (t t' : O) :
    w909024 b q t = w909024 b q t' ↔ ∃ e : O, t - t' = (q : O) * e := by
  rw [← w830384 b q (t - t'), w216449, sub_eq_zero]

theorem w607368 (b : Module.Basis D ℤ O) {q : ℕ} (π : O) {t t' : O}
    (h : w909024 b q t = w909024 b q t') : w909024 b q (π * t) = w909024 b q (π * t') := by
  obtain ⟨e, he⟩ := (w916472 b q t t').1 h
  rw [w916472]
  exact ⟨π * e, by rw [← mul_sub, he]; ring⟩

theorem w147857 (b : Module.Basis D ℤ O) {q s : ℕ} [NeZero q] (h : s ∣ q) (y : w778835 D q) :
    w909024 b s (w136914 b y) = fun j => ZMod.castHom h (ZMod s) (y j) := by
  funext j
  show ((b.repr (w136914 b y) j : ℤ) : ZMod s) = _
  rw [w577046, ZMod.castHom_apply, ZMod.cast_eq_val, Int.cast_natCast]

theorem w881554 (b : Module.Basis D ℤ O) {q s : ℕ} [NeZero q] (h : s ∣ q) (x : w778835 D q) (t : O) :
    w909024 b s (w136914 b (w251105 b x t)) = w909024 b s (w136914 b x + t) := by
  rw [w147857 b h, w575385, w147857 b h]
  funext j
  simp only [w251105, w909024, Pi.add_apply, map_add, map_intCast]

theorem w081283 (b : Module.Basis D ℤ O) {q s : ℕ} [NeZero q] (h : s ∣ q) (r : w778835 D q) (a : O) :
    w909024 b s (w136914 b (r - w909024 b q a)) = w909024 b s (w136914 b r - a) := by
  rw [w147857 b h, w216449, w147857 b h]
  funext j
  simp only [w909024, Pi.sub_apply, map_sub, map_intCast]

theorem w543757 (b : Module.Basis D ℤ O) {s M N : ℕ} [NeZero N] [NeZero M]
    (hNM : N = s * M) (u : O) (c : w778835 D N) :
    (Finset.univ.filter fun z : w778835 D M => w909024 b N (u + (s : O) * w136914 b z) = c).card =
      if w909024 b s u = w909024 b s (w136914 b c) then 1 else 0 := by
  have hs : (s : ℤ) ≠ 0 := by
    intro h0
    apply NeZero.ne N
    rw [hNM, show s = 0 by exact_mod_cast h0, zero_mul]
  have w990699 : (N : ℤ) = s * M := by rw [hNM]; push_cast; ring
  have key : ∀ z : w778835 D M, w909024 b N (u + (s : O) * w136914 b z) = c ↔
      ∀ j, (N : ℤ) ∣ ((c j).val : ℤ) - (b.repr u j + s * (z j).val) := by
    intro z
    rw [funext_iff]
    refine forall_congr' fun j => ?_
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    simp [w909024, w017388, w577046, map_add]
  have w202116 : w909024 b s u = w909024 b s (w136914 b c) ↔ ∀ j, (s : ℤ) ∣ ((c j).val : ℤ) - b.repr u j := by
    rw [funext_iff]
    refine forall_congr' fun j => ?_
    simp only [w909024, w577046]
    exact ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _
  have inj : ∀ z z' : w778835 D M, w909024 b N (u + (s : O) * w136914 b z) = c →
      w909024 b N (u + (s : O) * w136914 b z') = c → z = z' := by
    intro z z' hz hz'
    rw [key] at hz hz'
    funext j
    have h1 := dvd_sub (hz' j) (hz j)
    have e : (s : ℤ) * (((z j).val : ℤ) - (z' j).val) =
        (((c j).val : ℤ) - (b.repr u j + s * (z' j).val)) -
          (((c j).val : ℤ) - (b.repr u j + s * (z j).val)) := by ring
    have h2 : (s : ℤ) * M ∣ s * (((z j).val : ℤ) - (z' j).val) := by rw [← w990699, e]; exact h1
    have h3 := Int.dvd_of_mul_dvd_mul_left hs h2
    have h4 : (((z' j).val : ℤ) : ZMod M) = (((z j).val : ℤ) : ZMod M) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 h3
    simpa using h4.symm
  split_ifs with hc
  · have hd := w202116.1 hc
    obtain ⟨k, hk⟩ : ∃ k : D → ℤ, ∀ j, (s : ℤ) * k j = ((c j).val : ℤ) - b.repr u j :=
      ⟨fun j => (((c j).val : ℤ) - b.repr u j) / s, fun j => Int.mul_ediv_cancel' (hd j)⟩
    have h0 : w909024 b N (u + (s : O) * w136914 b (fun j => (k j : ZMod M))) = c := by
      rw [key]
      intro j
      have hm : (M : ℤ) ∣ k j - (((k j : ZMod M)).val : ℤ) := by
        rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
        simp
      have e : ((c j).val : ℤ) - (b.repr u j + s * ((k j : ZMod M).val : ℤ)) =
          s * (k j - ((k j : ZMod M).val : ℤ)) := by rw [mul_sub, hk]; ring
      rw [w990699, e]
      exact mul_dvd_mul_left _ hm
    rw [Finset.card_eq_one]
    refine ⟨fun j => (k j : ZMod M), ?_⟩
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hz => inj _ _ hz h0, fun hz => hz ▸ h0⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z _ hz
    apply hc
    rw [w202116]
    intro j
    have h1 := (key z).1 hz j
    have h2 : (s : ℤ) ∣ ((c j).val : ℤ) - (b.repr u j + s * (z j).val) := dvd_trans ⟨M, w990699⟩ h1
    have e : ((c j).val : ℤ) - b.repr u j =
        (((c j).val : ℤ) - (b.repr u j + s * (z j).val)) + s * (z j).val := by ring
    rw [e]
    exact dvd_add h2 (dvd_mul_right _ _)

open Classical in
theorem w506706 {K : Type} [CommRing K] (b : Module.Basis D ℤ O) (ι : O →+* K) {π : O}
    {s ρ : ℕ} [NeZero ρ] (hπ : Ideal.span {π, (s : O)} = RingHom.ker ι) (w054901 : s ∣ ρ) (w : O) :
    (Finset.univ.filter fun r : w778835 D ρ => w909024 b s (π * w136914 b r) = w909024 b s w).card =
      if ι w = 0 then (Finset.univ.filter fun r : w778835 D ρ => w909024 b s (π * w136914 b r) = 0).card
      else 0 := by
  split_ifs with hw
  · have hmem : w ∈ Ideal.span {π, (s : O)} := by rw [hπ]; exact hw
    obtain ⟨a, e, hae⟩ := Ideal.mem_span_pair.1 hmem
    have hwa : w909024 b s w = w909024 b s (π * a) := by
      rw [← hae, w575385, mul_comm e, w350701,     add_zero, mul_comm a π]
    refine Finset.card_equiv (Equiv.subRight (w909024 b ρ a)) fun r => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.subRight_apply]
    rw [w607368 b π (w081283 b w054901 r a),       mul_sub, w216449, sub_eq_zero, hwa]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r _ hr
    apply hw
    obtain ⟨f, hf⟩ := (w916472 b s _ _).1 hr.symm
    have hmem : w ∈ Ideal.span {π, (s : O)} :=
      Ideal.mem_span_pair.2 ⟨w136914 b r, f, by linear_combination -hf⟩
    rw [hπ] at hmem
    exact (RingHom.mem_ker).1 hmem

end w944469

open w944469

open Classical in
theorem w709314 {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {π : O}
    {s N N₁ ρ M : ℕ} [NeZero N] [NeZero N₁] [NeZero ρ] [NeZero M]
    (hπ : Ideal.span {π, (s : O)} = RingHom.ker ι) (hNM : N = s * M) (w882606 : s ∣ N₁) (w054901 : s ∣ ρ) :
    ∃ K₀ : ℕ, ∀ (x : w778835 D N₁) (c : w778835 D N),
      (Finset.univ.filter fun w744206 : w778835 D ρ × w778835 D M =>
        w909024 b N (w136914 b (w251105 b x (π * w136914 b w744206.1)) + (s : O) * w136914 b w744206.2) = c).card =
        if ι (w136914 b c) = ι (w136914 b x) then K₀ else 0 := by
  refine ⟨(Finset.univ.filter fun r : w778835 D ρ => w909024 b s (π * w136914 b r) = 0).card, fun x c => ?_⟩
  have e1 : ∀ r : w778835 D ρ,
      (∑ z : w778835 D M, if w909024 b N (w136914 b (w251105 b x (π * w136914 b r)) + (s : O) * w136914 b z) = c then 1 else 0) =
        if w909024 b s (π * w136914 b r) = w909024 b s (w136914 b c - w136914 b x) then 1 else 0 := by
    intro r
    have w500537 : w909024 b s (w136914 b (w251105 b x (π * w136914 b r))) = w909024 b s (w136914 b c) ↔
        w909024 b s (π * w136914 b r) = w909024 b s (w136914 b c - w136914 b x) := by
      rw [w881554 b w882606, w575385, w216449, eq_sub_iff_add_eq, add_comm]
    rw [← Finset.card_filter, w543757 b hNM]
    exact if_congr w500537 rfl rfl
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_congr rfl fun r _ => e1 r,
    ← Finset.card_filter, w506706 b ι hπ w054901, map_sub, sub_eq_zero]

end w883580.Field.w892557
