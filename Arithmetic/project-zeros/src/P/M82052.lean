module

public import P.M81139
public import P.M40615
public import P.M34345
public import P.M55070

@[expose] public section

noncomputable section

namespace w920300.w403676.v774328

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466 MeasureTheory

variable {K : Type} [Field K] {M : w322504.{0} K}

namespace w668407

theorem w820447 {L : Type*} [w694147 L] {S Y Z : L} (hS : S ≤ Y) :
    val S - val (S ⊓ Z) ≤ w919496.v560712 Z Y := by
  have m := w919496.w391512 S Z
  have h1 : val (S ⊔ Z) ≤ val (Z ⊔ Y) := w919496.strict.monotone (sup_le (le_sup_right.trans' hS) le_sup_left)
  have h2 : val (Z ⊓ Y) ≤ val Z := w919496.strict.monotone inf_le_left
  unfold w919496.v560712
  linarith

theorem w338727 {m n : ℕ} {a : ℝ} (hm : a ∈ Set.Ioc ((m : ℝ) - 1) m) (hn : a ∈ Set.Ioc ((n : ℝ) - 1) n) :
    m = n := by
  have h1 : ⌈a⌉ = (m : ℤ) := Int.ceil_eq_iff.2 ⟨by push_cast; linarith [hm.1], by push_cast; exact hm.2⟩
  have h2 : ⌈a⌉ = (n : ℤ) := Int.ceil_eq_iff.2 ⟨by push_cast; linarith [hn.1], by push_cast; exact hn.2⟩
  exact_mod_cast h1.symm.trans h2

end w668407

open w668407 w175802 in
theorem w323269 (hM : M.v296260 = 1) (c : w569116 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b w669257 : ℕ} (hb : 1 ≤ b) (w457901 : b ∣ 2 * w669257) {θ : ℝ} (hθ : 0 ≤ θ) (w511358 : θ < b)
    (htop : ∀ x ≤ -κ * ((w669257 : ℝ) - b), c.step x = w657597.const ⊤)
    (hbot : ∀ x > κ * ((w669257 : ℝ) - b), c.step x = w657597.const ⊥) {z : M.F} (hz : w327685 z w669257) {q : ℕ} (hq : 2 * w669257 ≤ q) :
    ((q : ℝ) - (2 * w669257 : ℕ)) * w473527 g w669257 b (fun i => c.step (κ * ((i : ℝ) - w669257 - θ))) z ≤
      √(q : ℝ) * dist (w459726 (z.v933416 w669257) q) (v387518 c g hg hκ b w669257 θ q) := by
  classical
  have w378092 : ∀ n : ℕ, 2 * w669257 ≤ n → n ≤ q →
      w473527 g w669257 b (fun i => c.step (κ * ((i : ℝ) - w669257 - θ))) z ≤
        w919496.v560712 ((w459726 (z.v933416 w669257) q).step (n : ℝ)) ((v387518 c g hg hκ b w669257 θ q).step (n : ℝ)) := by
    intro n hn hnq
    have h := w820447 (Z := (w459726 (z.v933416 w669257) q).step (n : ℝ))
      (w740253 c hg hκ hb w457901 hθ w511358 htop hn hnq)
    rw [w322504.w230914, w322504.w230914] at h
    have hc := w399676 (M := M) (k := n - 2 * w669257) (q := q) (by omega)
      (w408787 g w669257 b fun i => c.step (κ * ((i : ℝ) - w669257 - θ))) (w022620 z w669257)
    rw [← w005511 hz hn hnq] at hc
    unfold w473527
    linarith
  have hint := w560912.w575189 (w459726 (z.v933416 w669257) q) (v387518 c g hg hκ b w669257 θ q)
  have hconst : ∀ n : ℕ, ∀ a ∈ Set.Ioc ((n : ℝ) - 1) n,
      w919496.v560712 ((w459726 (z.v933416 w669257) q).step a) ((v387518 c g hg hκ b w669257 θ q).step a) =
        w919496.v560712 ((w459726 (z.v933416 w669257) q).step (n : ℝ)) ((v387518 c g hg hκ b w669257 θ q).step (n : ℝ)) := by
    intro n a ha
    have hc : ⌈a⌉ = (n : ℤ) := Int.ceil_eq_iff.2 ⟨by push_cast; linarith [ha.1], by push_cast; exact ha.2⟩
    rw [w590277 hz q a, w023012 c hg hκ b w669257 θ q a, hc, Int.cast_natCast]
  have w347990 : ∀ n : ℕ, ∫ a in Set.Ioc ((n : ℝ) - 1) n,
      w919496.v560712 ((w459726 (z.v933416 w669257) q).step a) ((v387518 c g hg hκ b w669257 θ q).step a) =
        w919496.v560712 ((w459726 (z.v933416 w669257) q).step (n : ℝ)) ((v387518 c g hg hκ b w669257 θ q).step (n : ℝ)) := by
    intro n
    rw [setIntegral_congr_fun measurableSet_Ioc (hconst n), setIntegral_const]
    simp [Measure.real, Real.volume_Ioc]
  have hnn : ∀ a, 0 ≤ w919496.v560712 ((w459726 (z.v933416 w669257) q).step a) ((v387518 c g hg hκ b w669257 θ q).step a) :=
    fun a => sub_nonneg.2 (w919496.strict.monotone inf_le_sup)
  have hdisj : Set.Pairwise (↑(Finset.Ioc (2 * w669257) q) : Set ℕ)
      (Function.onFun Disjoint fun n : ℕ => Set.Ioc ((n : ℝ) - 1) n) := by
    intro m _ n _ hmn
    rw [Function.onFun, Set.disjoint_left]
    intro a ha hb
    exact hmn (w338727 ha hb)
  have hsum : ∑ n ∈ Finset.Ioc (2 * w669257) q,
      w919496.v560712 ((w459726 (z.v933416 w669257) q).step (n : ℝ)) ((v387518 c g hg hκ b w669257 θ q).step (n : ℝ)) ≤
        ∫ a, w919496.v560712 ((w459726 (z.v933416 w669257) q).step a) ((v387518 c g hg hκ b w669257 θ q).step a) := by
    rw [← Finset.sum_congr rfl fun n _ => w347990 n,
      ← integral_biUnion_finset _ (fun n _ => measurableSet_Ioc) hdisj fun n _ => hint.1.integrableOn]
    exact setIntegral_le_integral hint.1 (ae_of_all _ hnn)
  have hcard : (((Finset.Ioc (2 * w669257) q).card : ℕ) : ℝ) = (q : ℝ) - (2 * w669257 : ℕ) := by
    rw [Nat.card_Ioc, Nat.cast_sub hq]
  have w800715 : ((q : ℝ) - (2 * w669257 : ℕ)) * w473527 g w669257 b (fun i => c.step (κ * ((i : ℝ) - w669257 - θ))) z ≤
      ∑ n ∈ Finset.Ioc (2 * w669257) q,
        w919496.v560712 ((w459726 (z.v933416 w669257) q).step (n : ℝ)) ((v387518 c g hg hκ b w669257 θ q).step (n : ℝ)) := by
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [Finset.mem_Ioc] at hn
    exact w378092 n (by omega) hn.2
  have w749115 : w357961.v296260 (M.Sub (Fin q)) = q := by
    rw [w322504.w414012, hM]
    simp
  calc _ ≤ _ := w800715
    _ ≤ _ := hsum
    _ ≤ √(w357961.v296260 (M.Sub (Fin q))) * dist (w459726 (z.v933416 w669257) q) (v387518 c g hg hκ b w669257 θ q) := hint.2
    _ = _ := by rw [w749115]

end w920300.w403676.v774328
