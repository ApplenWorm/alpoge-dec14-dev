module
public import P.M76093

public section

noncomputable section
namespace w439130.w250134.w618655
open w357961 w357961.w560388.w846893 MvPolynomial w439130.V.w618655

private theorem w814784 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 g P)
    (hg : g ≤ g') : v992012 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem v810778.w725385 {ι : Type} [Fintype ι] [DecidableEq ι] {𝒟 : v810778 ι}
    {g g' : ℕ} (h : 𝒟.v686540 g) (hg : g ≤ g') : 𝒟.v686540 g' where
  card_le := h.card_le.trans hg
  bounded l := ⟨(h.bounded l).1.trans hg, fun k => w814784 ((h.bounded l).2 k) hg⟩
  pos := h.pos
  w792418 := w814784 h.w792418 hg
  w531426 := h.w531426
  w654845 := h.w654845

private theorem w746719 {G : ℕ → ℕ} (hG : w767388 G) (x : ℕ) : 11 * x + 2 ≤ G x := by
  refine le_trans ?_ (hG.2 x)
  rcases x with _ | x
  · norm_num
  · have h3 : 11 * (x + 1) + 2 ≤ (x + 1 + 2) ^ 3 := by
      ring_nf
      nlinarith [Nat.zero_le (x ^ 3), Nat.zero_le (x ^ 2)]
    exact h3.trans (Nat.pow_le_pow_right (by omega) (by omega))

private theorem w453411 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private theorem w220548 {G : ℕ → ℕ} (hG : w767388 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  refine monotone_nat_of_le_succ (f := fun n => G^[n] b) (fun n => ?_) h
  rw [Function.iterate_succ_apply']
  exact w453411 hG _

private theorem w031742 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : 9 * G g + 2 ≤ G' g :=
  calc 9 * G g + 2 ≤ 11 * G g + 2 := by omega
    _ ≤ G^[2] g := w746719 hL.1          _
    _ ≤ G^[99] g := w220548 hL.1         (by norm_num) g
    _ ≤ G' g := hL.2 g

private theorem w218376 {G G' : ℕ → ℕ} (hL : Lift G G') (g a : ℕ) :
    G ((g + 1) * (a + 1)) + (G ((g + 1) * (a + 1)) + (9 * G g + 2)) ≤ G' (g + a) := by
  have hg : G g ≤ G ((g + 1) * (a + 1)) := hL.1.1 (by nlinarith)
  have h1 : (g + 1) * (a + 1) ≤ G (g + a) :=
    calc (g + 1) * (a + 1) ≤ (g + a + 2) ^ 2 := by nlinarith
      _ ≤ (g + a + 2) ^ (g + a + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G (g + a) := hL.1.2 _
  calc _ ≤ 11 * G ((g + 1) * (a + 1)) + 2 := by omega
    _ ≤ G (G ((g + 1) * (a + 1))) := w746719     hL.1 _
    _ ≤ G^[3] (g + a) := hL.1.1 (hL.1.1 h1)
    _ ≤ G^[99] (g + a) := w220548 hL.1           (by norm_num) _
    _ ≤ G' (g + a) := hL.2 _

private theorem w296212 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {κ : Type}
    {dep : κ → ℕ} {ω : κ → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : w271546 p dep K ω γ ≤ w271546 p dep K ω γ' :=
  fun _ hQ => (w606670 (p := p)).2 fun a ha => ((w606670 (p := p)).1 hQ a ha).trans h

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] {ι : Type}

private theorem w123966 (hC : w856342) (f : MvPolynomial ι ℤ) (n : ℕ) :
    w899055 p K (f ^ n) = w899055 p K f ^ n := by
  rw [(hC p K ι (f ^ n)).2.1, (hC p K ι f).2.1, map_pow, map_pow]

private theorem w720302 (hC : w856342) (x : w300491 p ι K) (f : MvPolynomial ι ℤ) :
    ev K _ x (w899055 p K f) = (aeval x f).coeff 0 ^ p := by
  rw [w899055, map_pow, (hC p K ι f).2.2 K x 0 two_pos]

private theorem w239231 (hC : w856342) (u : ι) :
    w899055 p K (X u) ∈ w271546 p (fun _ : ι => 2) K 1 1 := by
  have h0 := ((hC p K ι (X u)).1 1 1 1 (totalDegree_X u).le zero_le_one fun _ => le_rfl).1
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simpa [w899055, hp] using w539713 h0 p

theorem w622158 : w827254 := by
  intro hC hRS G G' hL w790653 hN ι _ _ 𝒟 g hg
  obtain ⟨hS, hrel, w083319, -⟩ := w790653 ι 𝒟 g hg
  refine ⟨9 * G g + 2, w031742 hL g, fun a => ?_⟩
  obtain ⟨e, he, hNF⟩ := hN ι 𝒟 ((g + 1) * (a + 1)) (v810778.w725385 hg (by nlinarith))
  refine ⟨e, G ((g + 1) * (a + 1)) + (9 * G g + 2),
    (Nat.add_le_add_right he _).trans (w218376 hL g a),
    fun p _ K _ _ _ hp u τ t₀ γ P R x₀ hτ w261715 hP hR hV hx₀ w713276 => ?_⟩
  have w816096 : ∀ x : w300491 p ι K, w090242 (Set.range 𝒟.rel) 𝒟.E x →
      w090242 (Set.range 𝒟.rel) 𝒟.v511422 x := by
    rintro x ⟨hx, hxE⟩
    obtain ⟨q, hq⟩ := hg.w531426
    refine ⟨hx, fun h0 => hxE ?_⟩
    rw [hq, map_mul, WittVector.mul_coeff_zero, h0, zero_mul]
  have hx₁ := w816096 x₀ hx₀
  have w751416 : (w418905 p K 𝒟.v511422).coeff 0 ≠ 0 := fun h => hx₁.2 (by
    rw [← (hC p K ι 𝒟.v511422).2.2 K x₀ 0 two_pos, h, map_zero])
  obtain ⟨𝒯, hT⟩ := hRS ι _ 𝒟.rel 𝒟.v511422 (G g) hS (fun l => (hrel l).1) w083319.1 p K hp w751416
  have w535100 : ((a * g : ℕ) : ℝ) ≤ G ((g + 1) * (a + 1)) := by
    exact_mod_cast (by nlinarith : a * g ≤ (g + 1) * (a + 1)).trans (w453411 hL.1 _)
  have w795580 : ∀ Q ∈ w271546 p (fun _ : ι => 2) K 1 g,
      𝒯 (Q ^ a) ∈ w271546 p _ K 1 ((G ((g + 1) * (a + 1)) + (9 * G g + 2) : ℕ) : ℝ) := by
    intro Q hQ
    refine w296212 p K ?_
      (hT.degree 1 1 _ zero_le_one (fun _ => by simp) _ (w539713 hQ a))
    push_cast at w535100 ⊢
    linarith
  have hu := w239231 p K hC u
  have hA : P ^ a - w899055 p K (X u) ^ a * R ^ a ∈
      w271546 p (fun _ : ι => 2) K 1 ((g + 1) * (a + 1) : ℕ) := by
    refine Submodule.sub_mem _ (w296212 p K ?_ (w539713 hP a))
      (w296212 p K ?_ (w294710 (w539713 hu a) (w539713 hR a)))
    · push_cast
      nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a), (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    · push_cast
      nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a), (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have w225853 := hT.null _ _ (hNF p K _ hA fun x hx => by
    rw [map_sub, map_mul, map_pow, map_pow, map_pow, w720302 p K hC, aeval_X, hV x hx, mul_pow,
      sub_self])
  have key : 𝒯 (w899055 p K 𝒟.E ^ e * (P ^ a - w899055 p K (X u) ^ a * R ^ a)) =
      w899055 p K 𝒟.E ^ e * (𝒯 (P ^ a) - w899055 p K (X u) ^ a * 𝒯 (R ^ a)) := by
    rw [← w123966 p K hC 𝒟.E e, hT.w800170, map_sub, ← w123966 p K hC (X u) a, hT.w800170]
  refine ⟨𝒯 (P ^ a), 𝒯 (R ^ a), hT.degree τ t₀ _ ((hτ u).1.trans (hτ u).2) hτ _ (w539713 w261715 a),
    w795580 P hP, w795580 R hR, key ▸ w225853, ?_⟩
  rw [hT.value x₀ hx₁, map_pow]
  exact mul_ne_zero (pow_ne_zero _ hx₁.2) (pow_ne_zero _ w713276)

end w439130.w250134.w618655
