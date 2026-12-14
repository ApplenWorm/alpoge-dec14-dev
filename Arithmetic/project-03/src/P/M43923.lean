import P.M41203
import P.M65050
import P.M77359
import P.M68223
import P.M84038
import P.M27034

namespace w595962

open w242173.K Matrix Complex w439130.w611278 w277889

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem w512720 (hM : M ≠ 0) : Finite (v697191 g M) := by
  have h : 0 < 4 * M ^ 2 := by positivity
  refine Finite.of_injective (β := (w529675 (Fin g) M → w529675 (Fin g) M) ×
    (w529675 (Fin g) M → Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ)))
    (fun s => (s.map, fun b => ⟨s.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (s.w033751 b)⟩)) fun s t e => ?_
  exact v697191.ext (congrArg Prod.fst e) (funext fun b => congrArg Subtype.val (congrFun (congrArg Prod.snd e) b))

private theorem w089666 (hM : M ≠ 0) (s : v697191 g M) (b c : w529675 (Fin g) M) :
    ‖s.phase b‖ = 1 ∧ ‖w855666 c‖ = 1 :=
  ⟨norm_eq_one_of_pow_eq_one (s.w033751 b) (by positivity), norm_eq_one_of_pow_eq_one (w864774 c) (by positivity)⟩

private theorem w921157 (hM : M ≠ 0) (s : v697191 g M) (h : w421579 Ω) (b : w529675 (Fin g) M) :
    ‖s.null Ω b‖ = ‖w385834 Ω (v749107 (s.map b))‖ := by
  rw [v697191.null, w360781 h.1, norm_mul, norm_mul, (w089666 hM s b b).1,
    (w089666 hM s b _).2, one_mul, one_mul]

private theorem w269196 (hM : M ≠ 0) (s : v697191 g M) (h : w421579 Ω) (f : Frame g M) :
    ‖s.v489398 Ω f‖ = ‖w283965 Ω fun i => v749107 (s.map (f i))‖ ^ 4 := by
  rw [v697191.v489398, w282201 h, norm_pow, norm_mul, norm_mul, norm_prod, norm_prod,
    Finset.prod_eq_one fun i _ => (w089666 hM s (f i) (f i)).1,
    Finset.prod_eq_one fun i _ => (w089666 hM s (f i) _).2, one_mul, one_mul]
  rfl

private theorem v016495 {s t : v697191 g M} {W Z : Matrix (Fin g) (Fin g) ℂ} (hs : s.w891620 Ω W)
    (ht : t.w891620 Ω Z) (n : ℂ) : ∃ c : ℂ, c ≠ 0 ∧ s.null W = c • t.null Z ∧
      n • s.v489398 W = c ^ (4 * w277345 g) • n • t.v489398 Z := by
  obtain ⟨c, hc, h₁, h₂⟩ := hs
  obtain ⟨d, hd, k₁, k₂⟩ := ht
  refine ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) hd, ?_, ?_⟩
  · rw [mul_smul, ← k₁, h₁, inv_smul_smul₀ hc]
  · rw [smul_comm, mul_pow, mul_smul, ← k₂, h₂, inv_pow, inv_smul_smul₀ (pow_ne_zero _ hc)]

theorem w051376 (g : ℕ) {r : ℝ} (hr : 0 < r) : ∃ N : ℕ, ∀ M, N ≤ M → Even M →
    ∃ (S : Type) (_ : Fintype S) (X : w127848 (Sym2 (Fin g)) (w529675 (Fin g) M) (Frame g M) S (4 * w277345 g)),
      (∀ χ, w134742 χ → X.w155511 χ (Real.pi / (32 * (g + 1).factorial))) ∧ X.w885911 (fun f _ z => z f) r ∧
      ∃ (s : S) (n : ℕ), n ≠ 0 ∧ ∀ Ω, w421579 Ω → ∃ ξ ∈ X.domain, X.null s ξ = w667951 M Ω ∧
        X.form s ξ = fun f => n * w593078 M Ω f ^ 4 := by
  obtain ⟨N, hN⟩ := w973953 g (r := r / 4) (by positivity)
  refine ⟨N + w493923 g + 1, fun M hNM h₂ => ?_⟩
  have hM : M ≠ 0 := by omega
  have hL : w493923 g ≤ M := by omega
  have := w512720 (g := g) hM
  obtain ⟨c, hc, low⟩ := hN M (by omega)
  obtain ⟨n, hn⟩ : ∃ n, n = M ^ (8 * Fintype.card (Option (w574215 g))) := ⟨_, rfl⟩
  have n0 : n ≠ 0 := hn ▸ pow_ne_zero _ hM
  obtain ⟨R, hR⟩ : ∃ R, R = 4 * (g + 1).factorial := ⟨_, rfl⟩
  have w669257 : R ≠ 0 := by rw [hR]; positivity
  have im : ∀ Ω : Matrix (Fin g) (Fin g) ℂ, v354052 Ω → w034953 (2 / R) Ω := hR ▸ (w561484 g).w258963
  let X : w127848 (Sym2 (Fin g)) (w529675 (Fin g) M) (Frame g M) {s : v697191 g M // s.v223920}
      (4 * w277345 g) :=
    { domain := {ξ | w421579 (v348260 M ξ)}
      reduced := {ξ | v354052 (v348260 M ξ)}
      null := fun s ξ => s.1.null (v348260 M ξ)
      form := fun s ξ => (n : ℂ) • s.1.v489398 (v348260 M ξ)
      size := fun ξ => w090844 (v348260 M ξ)
      isOpen := w187598
      isPreconnected := w487032
      w633720 := fun ξ hξ => v354052.w499241 hξ
      w270036 := fun ξ hξ t ht => w048728 hξ ht
      w839617 := fun s b => s.1.w839617 hM b
      w400264 := fun s f => by
        simpa only [hn, Nat.cast_pow, Pi.smul_apply, smul_eq_mul] using s.1.w400264 hM f
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₃⟩ := s'.2.1 Ω h₁
        obtain ⟨w005195, rfl⟩ := w615091 hM k₁.1
        exact ⟨w005195, k₁, v016495 h₃ k₃ n⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₂⟩ := w453894 h₁
        obtain ⟨t, k₃, k₄⟩ := w423476 hM h₂ h₁ k₂
        obtain ⟨w005195, rfl⟩ := w615091 hM k₁.symm
        exact ⟨⟨t, k₃⟩, w005195, k₁, v016495 h₃ k₄ n⟩
      upper := by
        refine ⟨M ^ 2 * (2 * g + 2) * R, max (12 ^ (R * g)) (n * ((Fintype.card (Option (w574215 g))).factorial •
          (12 ^ (R * g)) ^ Fintype.card (Option (w574215 g))) ^ 4), {ξ | w034953 (1 / R) (v348260 M ξ)},
          fun ξ hξ x => le_trans ?_ (im _ hξ x), fun ξ hξ => w034953.v458770 (by positivity) hξ,
          fun ξ hξ B hB t ht => (im _ hξ).shift w669257 hB ht, fun s ξ hξ => ?_⟩
        · exact mul_le_mul_of_nonneg_right (by gcongr; norm_num) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
        have k : w421579 (v348260 M ξ) := w034953.v458770 (by positivity) hξ
        refine ⟨fun b => le_max_of_le_left ?_, fun f => le_max_of_le_right ?_⟩
        · rw [w921157 hM _ k, ← w279448 k.1]
          exact w351552 w669257 hξ _ _
        · rw [Pi.smul_apply, norm_smul, w269196 hM _ k, Complex.norm_natCast]
          gcongr
          exact det_le (abv := NormedField.toAbsoluteValue ℂ) fun i j => w351552 w669257 hξ _ _
      lower := fun s ξ hξ => by
        obtain ⟨b, hb⟩ := v354052.w801792 hξ hL
        obtain ⟨a, rfl⟩ := s.1.surjective b
        exact ⟨a, hb.trans_eq (w921157 hM _ (v354052.w499241 hξ) a).symm⟩
      compact := fun t => ⟨_, w118076 hM (w256963 g t), fun ξ hξ => hξ.1.w499241,
        fun ξ hξ k => ⟨hξ, k⟩⟩
      w232633 := fun s ξ hξ u v hd => by
        refine w526190 hM (v354052.w752385 hξ hL (w587005 v) (c := u) fun b => ?_)
        obtain ⟨a, rfl⟩ := s.1.surjective b
        have p := w089666 hM s.1 a (s.1.map a)
        have p0 : s.1.phase a * w855666 (s.1.map a) ≠ 0 := by
          rw [← norm_ne_zero_iff, norm_mul, p.1, p.2]
          norm_num
        have k := (hd a).const_mul (s.1.phase a * w855666 (s.1.map a))⁻¹
        simp only [v697191.null, w360781 (w587005 _), ← mul_assoc (s.1.phase a),
          mul_left_comm u, inv_mul_cancel_left₀ p0] at k
        simpa only [w945310] using k }
  obtain ⟨s, s₁, s₂⟩ := v697191.w280352 (g := g) (M := M)
  refine ⟨_, Fintype.ofFinite _, X, fun χ hχ => ⟨12 ^ (2 * (g + 1).factorial * g), fun t ξ hξ => ?_⟩,
    ⟨c ^ 4, by positivity, fun t ξ hξ => ?_⟩,
    ⟨s, s₁⟩, n, n0, fun Ω w976298 => ?_⟩
  · obtain ⟨a, ha⟩ := t.1.w537560 χ hχ (v422919 4 (1, 0)) ⟨_, sub_zero _⟩
    exact ⟨a, (w921157 hM _ (v354052.w499241 hξ) _).trans_le (v354052.w233724 hξ ha)⟩
  · obtain ⟨f, hf⟩ := low _ hξ
    obtain ⟨f, rfl⟩ := t.1.surjective.comp_left f
    refine ⟨f, ?_⟩
    change _ ≤ ‖(n : ℂ) • t.1.v489398 (v348260 M ξ) f‖
    rw [norm_smul, w269196 hM _ (v354052.w499241 hξ), Complex.norm_natCast]
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 n0.bot_lt))
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) hf 4)
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  · obtain ⟨ξ, rfl⟩ := w615091 hM w976298.1
    exact ⟨ξ, w976298, (s₂ _).1, congrArg ((n : ℂ) • ·) (s₂ _).2⟩

end w595962
