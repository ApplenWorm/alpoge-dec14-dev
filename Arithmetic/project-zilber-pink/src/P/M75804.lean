import P.M11057

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.v169275.P
open w581521.w397618 Matrix Polynomial
open w581521.w397618.w534253 hiding X ext

variable {T : w534253} {m m' : T.w558391} {V : ValuationSubring ℂ} {p : ℕ} {κ κ' : Type} [Field κ] [Field κ'] {r : m.A V ⊤ →+* κ}
  {r' : m'.A V ⊤ →+* κ'}
theorem w111434 {χ : κ' →+* κ} : w943908 χ.fieldRange ⊤ 1 ↔ Function.Surjective χ := by
  refine ⟨fun ⟨_, b, h⟩ y => ?_, fun h => ⟨le_top, fun _ => 1, fun y _ =>
    (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun _ => ⟨y, h y⟩, (Fin.sum_univ_one _).trans (mul_one y)⟩⟩⟩
  have k : ∀ y, ∃ c, χ c * b 0 = y := fun y => ((Submodule.mem_span_range_iff_exists_fun _).1 (h y trivial)).elim fun c e =>
    (c 0).2.imp fun a q => by rw [q, ← e, Fin.sum_univ_one]; rfl
  obtain ⟨⟨c, e⟩, c', rfl⟩ := k 1, k y
  exact ⟨c' / c, by rw [map_div₀, div_eq_mul_inv, inv_eq_of_mul_eq_one_right e]⟩
theorem w110703 {A : Type} [CommRing A] (r : A →+* κ) {b : κ} : r.IsIntegralElem b ↔ ∀ O : ValuationSubring κ, (∀ a, r a ∈ O) → b ∈ O :=
  let _ := r.toAlgebra
  ⟨fun h O => v974137.T.w090660 h O, v974137.T.w566315⟩
theorem w382937 {ι : Type} [Fintype ι] (O : ValuationSubring κ) (u : ι → κ) (h : ∃ i, u i ≠ 0) {y : κ} (e : O.valuation y = 1) :
    ∃ l, u l ≠ 0 ∧ O.valuation (u l * (y / u l)) = 1 ∧ ∀ i, u i * (y / u l) ∈ O :=
  (v563462 O u h).imp fun l a => ⟨a.1, by rwa [mul_div_cancel₀ _ a.1], fun i => by
    rw [mul_div_left_comm]; exact mul_mem (w626910.1 e).2.1 (a.2 i)⟩

theorem w672876 (G : w161820 m V p) (R : w583508 r) (cp : m.w388782 V) {j : ℕ} {b : κ} (d : w861256 r j b)
    (h : ∀ c ∈ m.χ, ∀ I, ∃ (N : ℕ) (a : m.A V ⊤), r ⟨_, w705612 G c I⟩ ^ N * b = r a) : r.IsIntegralElem b := (w110703 r).2 fun O o => by
  obtain ⟨l, w702372, l1, w079641⟩ := w382937 O (fun i => r (w470140 m V i)) (w292884 R G) (map_one _)
  obtain ⟨c, hc, I, k, -⟩ := w261103 G cp (.id κ) _ (fun a _ => o a) w079641 l l1
  obtain ⟨N, a, e⟩ := h c hc I
  have := w479638 (O := O.toSubring) (.id κ) _ (fun a _ => o a) w079641 a
  rw [(w770587 R).1 d a (_ ^ N) (by rw [map_pow, mul_comm, e]), eval₂_mul, mul_comm, map_pow, eval₂_pow, eval₂_monomial] at this
  simpa [mul_assoc, w702372] using mul_mem (v058612 (by rw [map_pow, k, one_pow]) this) (pow_mem (o (w470140 m V l)) j)

theorem w448229 (w293067 : w507291) (w962180 : w876214) : w157879 := by
  intro T m m' V p κ κ' _ _ r r' G G' R R' can cp w423014 χ g
  have w718515 := fun c hc I => w293067 T m m V p κ κ r r G G R R can c hc I ⟨_, w705612 G c I⟩ rfl
  obtain ⟨c₀, hc₀, I₀, h₀⟩ := w205784 G R
  obtain ⟨c₁, hc₁, I₁, h₁⟩ := w205784 G' R'
  obtain ⟨D₀, d₀⟩ := w718515 c₀ hc₀ I₀ h₀
  obtain ⟨D₁, d₁⟩ := w293067 T m' m' V p κ' κ' r' r' G' G' R' R' can c₁ hc₁ I₁ _ rfl h₁
  have j₀ := right_ne_zero_of_mul (right_ne_zero_of_mul (w204140 (r := r) G c₀ I₀ ▸ h₀))
  have j₁ := (_root_.map_ne_zero χ).2 (right_ne_zero_of_mul (right_ne_zero_of_mul (w204140 (r := r') G' c₁ I₁ ▸ h₁)))
  obtain ⟨θ, e₀⟩ : ∃ θ, θ = r ⟨_, v904923 G I₀⟩ * (of fun i b => D₀ i (χ (r' (w470140 m' V (I₁ b))))).det ^ T.k / χ (r' ⟨_, v904923 G' I₁⟩) :=
    ⟨_, rfl⟩
  have key : ∀ {c I D}, w927134 p r c I D → ∀ I', θ * χ (r' ⟨_, v904923 G' I'⟩) =
      r ⟨_, v904923 G I⟩ * (of fun i b => D i (χ (r' (w470140 m' V (I' b))))).det ^ T.k := fun {c I D} d I' => by
    have a := w102136 d (.id κ) D₀ fun b => χ (r' (w470140 m' V (I' b)))
    simp only [RingHom.id_apply] at a
    rw [d₁.jac I' ⟨_, v904923 G' I₁⟩ _ rfl rfl, d₀.jac I ⟨_, v904923 G I₀⟩ _ rfl rfl, mul_assoc, ← mul_pow, ← a, w102136 d₁ χ D₀, map_mul,
      ← mul_assoc, e₀, div_mul_cancel₀ _ j₁, map_pow, mul_pow, mul_assoc]
  have w950310 : w861256 r 0 θ := e₀ ▸ w949073 (w867178 (w446380 (w689833 I₀)) (zero_mul T.k ▸ w116983 (w957960 fun i b =>
    w029119 d₀ G R hc₀ h₀ (g.1 _) i) T.k)) (w499180 R g (w446380 (w689833 I₁)))
  refine ⟨θ, ?_, w950310, fun j => w672876 G R cp (w867178 w950310 (g.1 j)) fun c hc I => (w962180 T m m V p κ κ r r G G R R c hc I _ rfl _
    fun O o u f => ?_).elim fun N a => ⟨_, a⟩⟩
  · choose u hu using fun b => w111434.1 g.2.1 (r (w470140 m V (I₀ b)))
    have := w102136 d₁ χ D₀ u
    simp only [hu, d₀.dual, det_one] at this
    exact e₀ ▸ div_ne_zero (mul_ne_zero j₀ (pow_ne_zero _ (left_ne_zero_of_mul_eq_one this.symm))) j₁
  obtain ⟨D, d⟩ := w718515 c hc I (w626910.1 u).1
  have w015032 : ∀ i a, D i (r a) ∈ O := fun i a => (d.reg i a ⟨_, w705612 G c I⟩ rfl).elim fun N ⟨b, e, _⟩ =>
    v058612 (by rw [map_pow, u, one_pow]) (e ▸ o b)
  have w741447 : ∀ i, ∀ y ∈ O, D i y ∈ O := fun i y a => by
    obtain ⟨b, b', w747348, w583709⟩ := f y a
    have := w015032 i b
    rw [← w583709, Derivation.leibniz] at this
    exact v058612 w747348 (by simpa using sub_mem this (mul_mem a (w015032 i b')))
  rw [w204140 G] at u
  obtain ⟨l, w702372, l1, w079641⟩ := w382937 O (fun i => χ (r' (w470140 m' V i))) ((w292884 R' G').imp fun _ => (_root_.map_ne_zero χ).2)
    (w078504 (o _) (o _) (w078504 (o _) (mul_mem (o _) (o _)) u).2).1
  have t0 : w861256 r 0 _ := w949073 (w446380 (a := w470140 m V (I 0)) (m.w617143 _)) (g.1 l)
  generalize r (w470140 m V (I 0)) / χ (r' (w470140 m' V l)) = t at l1 w079641 t0
  obtain ⟨-, -, I', -, k⟩ := w261103 G' w423014 χ t (fun a c => (g.2.2.le ⟨_, ⟨a, c, rfl⟩, rfl⟩).elim fun b e => e.2 ▸ o b) w079641 l l1
  refine v058612 k ?_
  convert mul_mem (mul_mem (w079641 j) (o ⟨_, v904923 G I⟩)) (pow_mem (w835024 (A := of fun i b => D i (χ (r' (w470140 m' V (I' b))) * t))
    fun i b => w741447 i _ (w079641 _)) T.k) using 1
  rw [w761915 d t0 fun b => g.1 _]
  linear_combination t ^ (T.k * (T.n + 1) + 1) * χ (r' (w470140 m' V j)) * key d I'

end w581521.v169275.P
