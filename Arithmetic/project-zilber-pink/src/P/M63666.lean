import P.M80636
import P.M89270
import P.M97688
import P.M64802
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
local instance (priority := 500) w399838.w930260.w265700 {Sₜ w324884} {w110917 : Type} {w973708 : w110917 → ℝ} {w : w110917 → ℕ} {h : w110917 → ℕ} {a : w110917 → ℕ} {κ : w110917 → ℕ} [w689790 : w399838.w930260.w488775 Sₜ (w399838.w930260.w369169 w973708 fun w187536 => delta% w581521.w569026.w725121.w477336 (w w187536) (h w187536) (a w187536) (κ w187536)) w324884] : w399838.w930260.w488775 Sₜ (w399838.w930260.w369169 w973708 fun w187536 => w581521.w569026.w725121.w477336 (w w187536) (h w187536) (a w187536) (κ w187536)) w324884 := w689790
local instance w399838.w930260.w566833 {Sₜ w324884} {w : ℕ} {h : ℕ} {a : ℕ} {κ : ℕ} [w689790 : w399838.w930260.w488775 Sₜ (w399838.w930260.w943200 (delta% w581521.w569026.w725121.w477336 w h a κ)) w324884] : w399838.w930260.w488775 Sₜ (w399838.w930260.w943200 (w581521.w569026.w725121.w477336 w h a κ)) w324884 := w689790
set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w725121
open Matrix w581521.L w581521.w926680 w581521.w964983.P w581521.w569026.w708367 w810138.w250134 MvPolynomial
open W (w137743 w093127 w039537 v699051 w748115 w921278 w213904 w739545 w467740 w409063 w225675 w997872 v426578 Int v658437 v413262 w134706)
open w964983 (v930430 v376252 w731612)
variable {D : w063846} {Γ : Subgroup (w473129 D.n)} {k : ℕ}
section
variable (D Γ) (y₀ : w295602 D.n ℝ) (t : Fin 2 → w427199 D.n ℚ) (η : ℝ) (B T : ℕ)
variable {D Γ y₀ t η B T}
end
theorem w309435 (cn : w731612) (w130284 : v783488.w832119) (w924829 : F.w311857) (w557745 : w056091) (w701320 : w052711) (fs : w219593) (w845117 : w902960) (w345994 : w416958) (low : w326734) (w152945 : w573523)
    (w833144 : w624149) : w729009 := fun η w512593 D₀ y₀ t₀ C n => by
  obtain ⟨c₀, _, -, h0⟩ := w557745 D₀ y₀ t₀ C n
  obtain ⟨⟨c₁, h1⟩, c₂, h2⟩ := w701320 n, w845117 D₀ C.w996675.1 n
  obtain ⟨⟨c₃, _, -, h3⟩, ⟨c₄, _, -, h4⟩, w319233, _, -, h5⟩ := w345994 D₀ y₀ t₀ C n, low D₀ y₀ t₀ C n, w152945 η w512593 D₀ y₀ t₀ C n
  obtain ⟨a₁, p1⟩ : w399838.w930260.w497977 fun W => n.factorial * (W ^ c₂ * W) * (5 * (W + 3) ^ c₁ * W ^ (c₄ + w319233)) ^ n + 1 := .v376620 <| show w497977 _ from by pb
  obtain ⟨a₂, p2⟩ : w399838.w930260.w497977 fun W => (W + 3) ^ c₁ * (n.factorial * (W ^ c₂ * W) * (2 * (W + 3) ^ c₁) ^ n * W ^ a₁) := .v376620 <| show w497977 _ from by pb
  obtain ⟨a₃, w042049⟩ : w399838.w930260.w497977 fun W => w477336 ((W + 3) ^ c₁) (W ^ (c₄ + w319233)) (W ^ a₁) (W * W ^ a₂) +
    (W ^ a₂ + 1) * w477336 ((W + 3) ^ c₁) (W ^ (c₄ + w319233)) (W ^ a₁) W := .v376620 <| show w497977 _ from by unfold w477336; pb
  obtain ⟨a₄, w182631⟩ : w399838.w930260.w497977 fun W => (W + 2 * W ^ a₃) ^ (c₃ + w319233 + 1) := .v376620 <| show w497977 _ from by pb
  beta_reduce at p1 p2 w042049 w182631
  refine ⟨a₄ + w319233, (), trivial, fun D ι X t s hn b E Γ Y B L k f hB hf => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = X + Y + k + 2 := ⟨_, rfl⟩
  rw [← hS] at hB ⊢
  have w649985 : 2 ≤ S := by omega
  have w087246 := (w182631 S w649985).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a₄ w319233))
  have w105579 : ∀ x c, x ≤ S + 2 * S ^ a₃ → c ≤ c₃ + w319233 + 1 → x ^ c ≤ B := fun x c u v =>
    (Nat.pow_le_pow_left u c).trans ((Nat.pow_le_pow_right (by omega) v).trans (w087246.trans hB))
  obtain ⟨c, -⟩ := w130284 D
  have ir := w403806 w924829 D
  haveI := v202846 ir
  obtain ⟨w, r, w579066, w247127, z, w617143, w020316⟩ := h1 D X hn s b.2.2.2.2.1 3 three_pos dvd_rfl
  replace w247127 : w ≤ (S + 3) ^ c₁ := w247127.trans (Nat.pow_le_pow_left (by omega) _)
  have G : ∃ (σ : w295602 D.n ℝ → Fin (v426578 D + 1) → ℂ) (h : ∀ i, w380327 D Γ 1 w (σ · i)), w161820 (w732858 D Γ) (fun i => mk (h i)) w (S ^ c₂ * S) := by
    obtain ⟨A, a1, a2⟩ := fs D 3 w r z three_pos dvd_rfl w579066 w617143 w020316
    refine ⟨fun x => A *ᵥ z x, fun i => w484330.2 ⟨w473002 Finset.univ fun j => (w902096 D).smul_mem (w617143 j).1 (A i j), fun γ q y m => ?_⟩,
      w113447 L.1 w579066 _ a1 (fun k f => a2 Γ Y k f L) fun k j f u v => (h2 D ι X Γ Y k j f s hn b L u v).trans (by gcongr <;> omega)⟩
    beta_reduce
    rw [show z (v089970 γ y) = D.w825404 (v930430 D γ) y ^ w • z y from funext fun j => (w617143 j).2 γ (L.1 q) y m, mulVec_smul]; rfl
  obtain ⟨e, he⟩ := w568974 s
  have en := he ▸ w221502.trans hn
  rw [he] at G
  obtain ⟨σ, hσ, G⟩ := G
  have w450000 : ∀ x c, x ≤ S → c ≤ c₄ + w319233 → x ^ c ≤ w * S ^ (c₄ + w319233) := fun x c u v =>
    (Nat.pow_le_pow_left u c).trans ((Nat.pow_le_pow_right (by omega) v).trans (Nat.le_mul_of_pos_left _ w579066))
  obtain ⟨u₀, ⟨u1, y₁, w223984, y2⟩, -, w991243⟩ := h4 D ι X t s hn b E B _ (w450000 _ _ (by omega) (by omega))
  replace u1 : w380327 D Γ 1 _ u₀ := ⟨u1.1, fun γ g => u1.2 γ (L.1 g)⟩
  obtain ⟨𝓛, -, o⟩ := h0 D ι X t s hn b E Γ Y B L
  have H : w387038 (w732858 D Γ) (w355979 D Γ (w039537 ι y₀) t η B (B ^ (a₄ + w319233))) (w723876 D t B) (mk u1) (w * S ^ (c₄ + w319233)) (S ^ a₃) := {
    mul := w180353
    res := w520953 L.1
    mem := ⟨w242872 u1, fun z => y2 (congrArg (w473680 ⟨y₁, w223984⟩) z)⟩
    w345994 := fun j l g m z => by
      obtain ⟨g, a, rfl⟩ := w008896 L.1 m
      exact Subtype.ext (funext fun y => h3 D ι X t s hn b E Γ Y j B g L (w105579 _ _ (by omega) (by omega)) a
        (fun l y u v x => congrFun z ⟨(0, l, y), u, x.1.1, v⟩) y y.2)
    w152945 := fun j l g m i => by
      haveI := (G.dim (w * S ^ (c₄ + w319233) + (w * S ^ (c₄ + w319233) + j))).1
      obtain ⟨z, w617143, -⟩ := w569348 L.1 (Module.finBasis ℂ (w732858 D Γ (w * S ^ (c₄ + w319233) + (w * S ^ (c₄ + w319233) + j))))
      choose g' g1 g2 using m
      have w236842 : ∀ x, ∃ (C : ℝ) (g'' : w417289 D), C ≠ 0 ∧ (w457959 D (w039537 ι y₀) t η Γ B (B ^ w319233) _ g'' ∧ w334057 D t B _ g'' 1) ∧
          w072722 D t B g'' = (C : ℂ) • (w723876 D t B (mk u1) * g x) := fun x => by
        choose! C hC using fun (p : Fin 2 × 𝓛) (m : w925012 D B (t p.1) p.2) =>
          (w991243 Γ Y j _ 0 _ _ L m (w301759 (g1 x) m (o _ _ m).1)).1
        obtain ⟨C', hC'⟩ := (Set.finite_range C).bddAbove
        have w420966 := w920373 (g1 x) u1
        have C0 : 0 < |C'| + 1 := by positivity
        refine ⟨(|C'| + 1)⁻¹, _, (inv_pos.2 C0).ne', ⟨w504318 (w119955 w420966 w263818 ((|C'| + 1)⁻¹ : ℝ))
          (Nat.pow_le_pow_right (w105579 1 0 (by omega) (by omega)) (by omega)), fun i l m y a => ?_⟩, by
            rw [← g2]; simp only [sub_zero]; rfl⟩
        obtain ⟨-, ⟨γ, v1, v2⟩, v3⟩ := o i l m
        rw [w499866, sub_zero, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 C0).le, inv_mul_le_iff₀ C0,
          ← w191001 cn (L.1 v1) a.1 ((w420966.1 i l m y a).2 γ v1)]
        linarith [hC (i, ⟨_, v2⟩) (v3 γ v1) _ (w003778 (L.1 v1) a), hC' ⟨(i, ⟨_, v2⟩), rfl⟩, le_abs_self C']
      choose C g'' w747348 w583709 w462446 using w236842
      obtain ⟨a, a0, a1⟩ := h5 D ι X t s hn b E Γ Y B L _ _ _ z g'' (by have := w450000 1 0 (by omega) (by omega); omega)
        (w450000 _ _ (by omega) (by omega)) (w105579 _ _ (by omega) (by omega)) w617143 w583709
      refine a0 (funext fun x => (mul_eq_zero.1 (Fintype.linearIndependent_iff.1 i (fun x => a x * C x) (funext fun p => ?_)
        x)).resolve_right (Complex.ofReal_ne_zero.2 (w747348 x)))
      simp only [mul_smul, ← w462446, Finset.sum_apply]
      exact a1 _ _ p.2.1 _ p.2.2 }
  have f1 : ∀ x y, 1 ≤ y → x ≤ y → x ^ (e + 1) ≤ y ^ n := fun x y u v => (Nat.pow_le_pow_left v _).trans (Nat.pow_le_pow_right u en)
  obtain ⟨K, P, φ, R, r1, r2, w080042, w773159, w126696, w884570, w597132⟩ := w241745 G H (by positivity) (a := S ^ a₁) (lt_of_le_of_lt (Nat.mul_le_mul
    (Nat.mul_le_mul_right _ (Nat.factorial_le (by omega))) (f1 _ _ (Nat.succ_le_of_lt (by positivity)) (by gcongr))) (p1 S w649985))
    ⟨f, hf, rfl⟩ rfl (le_trans (by
      have := (Nat.mul_le_mul w247127 (Nat.mul_le_mul_right (S ^ a₁) (Nat.mul_le_mul (Nat.mul_le_mul_right (S ^ c₂ * S)
        (Nat.factorial_le en)) (f1 (2 * w) _ (Nat.succ_le_of_lt (by positivity)) (Nat.mul_le_mul_left 2 w247127))))).trans (p2 S w649985)
      have : k ≤ S := by omega
      unfold w477336
      generalize w * (_ * S ^ a₁) = N at *
      gcongr) (w042049 S w649985))
  obtain ⟨φ, f2, rfl⟩ := w008896 L.1 w773159
  obtain ⟨p, w207706, w694113⟩ := w008896 L.1 (G.ev r2)
  have p0 : mk w207706 ≠ 0 := fun z => w080042 (G.ind _ _ r2 (w694113.trans z))
  obtain ⟨u, w816711, w033666⟩ := w972899 w833144 cn c ir L.1 (fun i => (w484330.1 (hσ i)).1) w884570 w579066 f2 w207706
    (fun y m => (congrArg (w473680 ⟨y, m⟩) w694113).symm.trans (RingHom.congr_fun (w908342 hσ ⟨y, m⟩) P))
    (fun z => p0 (Subtype.ext (funext fun y => z y y.2))) fun y m => by
      have := congrArg (w473680 ⟨y, m⟩).toRingHom w597132
      rwa [Polynomial.hom_eval₂, w908342, map_zero, map_pow] at this
  obtain ⟨v, w337210, w574061⟩ := w008896 L.1 (G.mul H.mem.1 (w242872 w207706))
  refine ⟨u, _, v, w816711, r1.trans ((show _ ≤ S + 2 * S ^ a₃ by omega).trans ((Nat.le_self_pow (by omega) _).trans w087246)),
    ⟨w337210, by_contra fun z => mul_ne_zero H.mem.2 p0 (w574061.trans (Subtype.ext (funext fun y => by_contra fun n => z ⟨y, y.2, n⟩)))⟩,
    fun i l m y a v0 => mul_left_cancel₀ v0 ?_⟩
  have w727708 : u₀ y * p y = v y := congrArg (w473680 ⟨y, a.1⟩) w574061
  have w586233 : u₀ y * (p y * f i l y - φ y) = 0 := congrFun (w694113 ▸ w126696) ⟨(i, l, y), m, a⟩
  rw [← w727708]
  linear_combination -w586233 - u₀ y * w033666 y a.1
end w581521.w569026.w725121
