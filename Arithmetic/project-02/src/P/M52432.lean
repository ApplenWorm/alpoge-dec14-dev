import P.M08393
import P.M34890

section

open w403962.w732699
namespace w595962

open Height Module

def w545929 (g N c : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (Ω : Matrix (Fin g) (Fin g) ℂ)
  (a : w340506 (Fin g)) y x w, w021954 Ω → v760179 i y (w071700 N Ω) →
    v760179 i x (v779970 N Ω a) →
    v760179 i w (v466447 N Ω a) →
      (g + 1) * logHeight x + logHeight y ≤ logHeight w + c * finrank ℚ L

def w950587 : Prop := ∃ c : ℕ → ℕ → ℕ, Computable₂ c ∧ ∀ g N : ℕ, 2 * w493923 g ≤ N → 4 ∣ N →
    w545929 g N (c g N)

end w595962

end

section

open w403962.w732699
namespace w595962

open Matrix Complex w439130.w611278

variable {g N : ℕ}

private theorem w510315 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : w021954 Ω)
    (a b : w340506 (Fin g)) (l : Fin g → ℤ) :
    w244397 (2 * (w356441 b l ⬝ᵥ w635763 Ω a)) * term Ω b l =
      w244397 (-(w903786 a.1 ⬝ᵥ w635763 Ω a)) * w244397 (w040172 b a) * term Ω
        (a + b) l := by
  rw [mul_assoc, w891065 h.1, ← mul_assoc, ← w928827, neg_add_cancel, w922061, one_mul]

private theorem w466874 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : w021954 Ω)
    (a : w340506 (Fin g)) (b : v892385 (Fin g) N) :
    w899672 N (Ω, w635763 Ω a) (.inr b) (.inl (.inl true)) =
      w244397 (-(w903786 a.1 ⬝ᵥ w635763 Ω a)) * w855666 b * v761929 N Ω a b none := by
  simp only [w177509 (P := (Ω, w635763 Ω a)) h, Pi.smul_apply, smul_eq_mul, w393588,
    w485562, w510315 h, v761929,
    of_apply, w754681, Option.elim_none, ite_true, one_mul, tsum_mul_left]
  ring

private theorem w243101 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : w021954 Ω)
    (a : w340506 (Fin g)) (b : v892385 (Fin g) N)
    (j : Fin g) : w899672 N (Ω, w635763 Ω a) (.inr b) (.inl (.inr j)) =
      w244397 (-(w903786 a.1 ⬝ᵥ w635763 Ω a)) * w855666 b *
        (v761929 N Ω a b (some j) - a.1 j * v761929 N Ω a b none) := by
  have e : ∑' l, w356441 (w680086 b) l j * term Ω (a + w680086 b) l =
      w767398 Ω (a + w680086 b) (some j) - a.1 j * w767398 Ω
        (a + w680086 b) none := by
    rw [w754681, w754681, ← tsum_mul_left,
      ← (w547766 h.2 _ _).of_norm.tsum_sub
      ((w547766 h.2 _ _).of_norm.mul_left _)]
    refine tsum_congr fun l => ?_
    simp only [w356441, Option.elim, Prod.fst_add, Pi.add_apply, ofReal_add]
    ring
  simp only [w177509 (P := (Ω, w635763 Ω a)) h, Pi.smul_apply, smul_eq_mul, w393588,
    w485562, w510315 h, v761929,
    of_apply, ite_true, mul_left_comm (w356441 _ _ _), tsum_mul_left, e]
  ring

theorem w538370 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : w021954 Ω)
    (a : w340506 (Fin g)) : ∃ d : ℂ, 1 ≤ ‖d‖ ∧
    (∀ b : v892385 (Fin g) N,
      w304546 N Ω (w635763 Ω a) b = d * w855666 b * v779970 N Ω a b) ∧
      ∀ f, w867325 N f (Ω, w635763 Ω a) = d ^ (g + 1) * (∏ i,
        w855666 (f i)) * v466447 N Ω a f := by
  refine ⟨w244397 (-(w903786 a.1 ⬝ᵥ w635763 Ω a)), ?_, fun b => ?_, fun f => ?_⟩
  · rw [w647813, w635763, dotProduct_add, w563256, neg_im, add_im,
      ofReal_im, add_zero, w436402,
      w436713, mul_neg, neg_neg, Real.one_le_exp_iff]
    exact mul_nonneg Real.pi_pos.le (by simpa using h.2.posSemidef.dotProduct_mulVec_nonneg a.1)
  · exact w466874 h a b
  · rw [w867325, v466447,
      show w244397 (-(w903786 a.1 ⬝ᵥ w635763 Ω a)) ^ (g + 1) * ∏ i, w855666 (f i) =
      ∏ i, w244397 (-(w903786 a.1 ⬝ᵥ w635763 Ω a)) * w855666 (f i) by
        simp [Finset.prod_mul_distrib], ← det_mul_column,
      ← det_transpose, ← det_transpose (of _)]
    refine det_eq_of_forall_row_eq_smul_add_const (fun t => t.elim 0 fun j =>
      -(a.1 j : ℂ)) none rfl fun t i => ?_
    cases t with
    | none => simpa [v779970] using w466874 h a (f i)
    | some j =>
      simp only [transpose_apply, of_apply, submatrix_apply, Option.elim_some, id, w243101 h]
      ring

theorem w668028 (hN : 2 * w493923 g ≤ N) : ∃ r c : ℝ, 0 < c ∧
    4 ^ g * r < Real.pi / (32 * (g + 1).factorial) ∧ ∀ P : w312489 g, v354052 P.1 →
      ∃ f, c * Real.exp (-(r * w090844 P.1)) ≤ ‖w867325 N f P‖ ^ 4 := by
  have L₀ : (0 : ℝ) < w493923 g := by
    unfold w493923
    positivity
  have hN' : 2 * (w493923 g : ℝ) ≤ N := by exact_mod_cast hN
  have N₀ : (0 : ℝ) < N := by linarith
  refine ⟨4 * (4 * Real.pi * (g + 1) * g ^ 2 / N ^ 2), (1 / (2 * N ^ g)) ^ 4, by positivity,
    lt_of_le_of_lt ?_ (w148074 g), fun P hP => ?_⟩
  · rw [Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), mul_comm 4, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  obtain ⟨E, hE⟩ := hP.w499241.w643088
  obtain ⟨a, ha⟩ := E.surjective P.2
  obtain ⟨d, d₁, -, hd⟩ := w538370 (N := N) hP.w499241 a
  obtain ⟨f, hf⟩ := hP.w064698 (N := N) (by omega) a
  refine ⟨f, ?_⟩
  have e : ‖w867325 N f P‖ = ‖d‖ ^ (g + 1) * ‖v615937 P.1 fun i =>
    a + w680086 (f i)‖ := by
    have e₁ : v466447 N P.1 a f = (∏ i, w244397 (w040172 (w680086 (f i)) a)) *
      v615937 P.1 fun i => a + w680086 (f i) :=
      det_mul_column _ _
    rw [show P = (P.1, w635763 P.1 a) by rw [← hE, ha], hd, e₁]
    simp [w855666, w563256, w647813]
  rw [mul_assoc 4, ← mul_neg, show (4 : ℝ) * _ = (4 : ℕ) * _ from rfl, Real.exp_nat_mul, ← mul_pow,
    e]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  exact hf.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ d₁))
    (by positivity))

end w595962

end

section

open w403962.w732699
namespace w595962

open Matrix Complex w439130.w611278 w277889

variable {g N : ℕ}

private theorem w401746 (hN : N ≠ 0) (p : w432204 g N → Prop) :
    Finite {s // p s} ∧ Nat.card {s // p s} ≤ (N ^ (2 * g) * (4 * N ^ 2)) ^ (2 * N ^ (2 * g)) := by
  have h : 0 < 4 * N ^ 2 := by positivity
  let f : {s // p s} → w057356 g N → v892385 (Fin g) N × Polynomial.nthRootsFinset (4 * N ^ 2)
    (1 : ℂ) := fun s b =>
    (b.elim s.1.left s.1.right,
      ⟨s.1.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (s.1.w033751 b)⟩)
  have inj : Function.Injective f := fun s t e => Subtype.ext <| w432204.ext
    (funext fun b => congrArg Prod.fst (congrFun e (.inl b))) (funext fun b =>
      congrArg Prod.fst (congrFun e (.inr b)))
    (funext fun b => congrArg (·.2.1) (congrFun e b))
  refine ⟨.of_injective f inj, (Nat.card_le_card_of_injective f inj).trans ?_⟩
  have e : Nat.card (v892385 (Fin g) N) = N ^ (2 * g) := by simp [two_mul, pow_add]
  rw [Nat.card_fun, Nat.card_prod, Nat.card_sum, e, Nat.card_eq_finsetCard, ← two_mul]
  gcongr
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

private theorem w077515 (hM : N ≠ 0) (s : w432204 g N) (P : w312489 g)
    (r : w057356 g N)
    (t : w414299 g) : ‖s.w581994 P r t‖ = ‖w899672 N P (r.map s.left s.right) t‖ := by
  rw [w432204.w581994, Pi.smul_apply, norm_smul,
    norm_eq_one_of_pow_eq_one (s.w033751 r) (by positivity),
    one_mul]

private theorem w549382 (hM : N ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (h : w021954 Ω) (b : v892385 (Fin g) N) :
    ‖w667951 N Ω b‖ = ‖w498431 Ω (w680086 b)‖ := by
  rw [w360781 h.1, norm_mul, norm_eq_one_of_pow_eq_one (w864774 b) (by
    positivity),
    one_mul]

private theorem w500746 (hM : N ≠ 0) (s : w432204 g N) {P : w312489 g}
    (h : w021954 P.1)
    (a : v892385 (Fin g) N) :
      ‖s.w581994 P (.inl a) (.inl (.inl false))‖ = ‖w498431 P.1 (w680086 (s.left a))‖ :=
  (w077515 hM s P (.inl a) (.inl (.inl false))).trans (w549382 hM h (s.left a))

private theorem w167911 {F : ℂ → ℂ} {η c x : ℂ} {n : ℕ} (hn : n ≠ 0) (hη : η ^ n = 1)
    (h : HasDerivAt (fun t => η * F t) (c * (η * x)) 0) : HasDerivAt F (c * x) 0 := by
  have h0 : η ≠ 0 := fun e => by simp [e, hn] at hη
  simpa only [mul_left_comm c, inv_mul_cancel_left₀ h0] using h.const_mul η⁻¹

theorem w890027 (hN : 2 * w493923 g ≤ N) (h₂ : Even N) :
    ∃ (S : Type) (_ : Fintype S)
    (X : w056197 (Sym2 (Fin g) ⊕ Fin g) (v892385 (Fin g) N) (v892385 (Fin g) N)
      (Option (Fin g) → v892385 (Fin g) N) S 8
      (4 * (g + 1))) (r t : ℝ), X.v686540 (w563413 g N) ∧ 4 ^ g * r < t ∧
      (∀ χ, w134742 χ → X.w155511 χ t) ∧ X.w885911 r ∧
      ∃ (s : S) (n : ℂ), ∀ P : w312489 g, w021954 P.1 → ∃ ξ ∈ X.domain,
        X.base s ξ = w667951 N P.1 ∧
        X.fibre s ξ = w304546 N P.1 P.2 ∧ X.form s ξ = fun f =>
          n * w867325 N f P ^ 4 := by
  have hL : w493923 g ≤ N := by omega
  have hM : N ≠ 0 := (lt_of_lt_of_le (by unfold w493923; positivity) hL).ne'
  obtain ⟨fin, card⟩ := w401746 (g := g) hM w432204.v223920
  let := Fintype.ofFinite {s : w432204 g N // s.v223920}
  obtain ⟨o, o₁, o₂⟩ := w432204.w280352 (g := g) (M := N)
  obtain ⟨w669257, hR⟩ := w410065 g
  have hC := w956373 g hM (mul_ne_zero two_ne_zero w669257)
  obtain ⟨n, hn⟩ : ∃ n, n = N ^ (8 * Fintype.card (Option (Fin g))) := ⟨_, rfl⟩
  let W (s : w432204 g N) (P : w312489 g) (f : Option (Fin g) →
    v892385 (Fin g) N) : ℂ :=
    (of fun i t : Option (Fin g) => s.w581994 P (.inr (f i)) (.inl (t.elim (.inl true) .inr))).det
  have c₁ : Fintype.card (Sym2 (Fin g) ⊕ Fin g) ≤ (g + 2) ^ 2 := by
    have := Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := Fin g))
    rw [Fintype.card_prod, Fintype.card_fin] at this
    rw [Fintype.card_sum, Fintype.card_fin]
    nlinarith
  have c₂ : Fintype.card (v892385 (Fin g) N) = N ^ (2 * g) := by simp [two_mul, pow_add]
  have c₃ : N ^ (2 * g) ≤ N ^ (2 * g * (g + 1)) := Nat.pow_le_pow_right hM.bot_lt (by nlinarith)
  have ex : ∀ (s : w432204 g N) f, w787938 {ξ | w021954 (w517456 N ξ).1}
    (w563413 g N) fun ξ =>
      w759223 (w175881 g N) ξ ^ (4 * (g + 1)) * (n * W s (w517456 N ξ) f ^ 4) :=
        fun s f => by
    have k := s.w691111 hM (fun i => .inr (f i)) fun t => .inl (t.elim (.inl true) .inr)
    rw [← hn] at k
    simp only [Sum.isRight_inr, Finset.filter_true, Finset.card_univ, Fintype.card_option,
      Fintype.card_fin] at k
    refine k.mono (le_trans ?_ (show 4 * ((g + 2) * (N ^ 2 + N + 2 + 2 * g + (g + 2) ^ 2) +
      (g + 1).factorial) ≤ _ by
      unfold w563413; omega))
    nlinarith [Nat.mul_le_mul_left (g + 1) c₁]
  have up : ∀ (s : w432204 g N) ξ, w619606 N (2 * w697047 g) (w517456 N ξ) →
      (∀ r t, ‖s.w581994 (w517456 N ξ) r t‖ ≤ w563413 g N) ∧
        ∀ f, ‖n * W s (w517456 N ξ) f ^ 4‖ ≤ w563413 g N := fun s ξ hξ => by
    have k := fun r t =>
      (w077515 hM s _ r t).trans_le (hC _ (w619606.v458770 (mul_ne_zero two_ne_zero w669257) hξ) hξ _ _)
    have le : n * ((g + 1).factorial * (3 ^ ((g + 4) * (2 * w697047 g)) * 4 ^ g) ^ (g +
      1)) ^ 4 ≤ w563413 g N := by
      rw [hn, Fintype.card_option, Fintype.card_fin]
      exact Nat.le_add_left _ _
    generalize 3 ^ ((g + 4) * (2 * w697047 g)) * 4 ^ g = C at k le
    refine ⟨fun r t => (k r t).trans (Nat.cast_le.2 (le_trans ?_ le)), fun f =>
      le_trans ?_ (Nat.cast_le.2 le)⟩
    · exact (((Nat.le_self_pow g.succ_ne_zero C).trans (Nat.le_mul_of_pos_left _
        (g + 1).factorial_pos)).trans
        (Nat.le_self_pow four_ne_zero _)).trans (Nat.le_mul_of_pos_left _
          (hn ▸ pow_pos hM.bot_lt _))
    · rw [norm_mul, norm_pow, Complex.norm_natCast]
      push_cast
      gcongr
      exact (det_le (abv := NormedField.toAbsoluteValue ℂ) fun i j => k _ _).trans_eq (by simp)
  have both : ∀ {s t : w432204 g N} {P Q Z}, s.w891620 P Q → t.w891620 P Z → ∃ c d : ℂ,
    c ≠ 0 ∧ d ≠ 0 ∧
      (fun a => s.w581994 Q (.inl a) (.inl (.inl false))) = c • (fun a =>
        t.w581994 Z (.inl a) (.inl (.inl false))) ∧
      (fun b => s.w581994 Q (.inr b) (.inl (.inl true))) = d • (fun b =>
        t.w581994 Z (.inr b) (.inl (.inl true))) ∧
      (fun f => n * W s Q f ^ 4) = (c ^ 8 * d ^ (4 * (g + 1))) • fun f => n * W t Z f ^ 4 := by
    rintro s t P Q Z ⟨c, d, hc, hd, h₁⟩ ⟨c', d', hc', hd', h₃⟩
    refine ⟨c' / c, d' / d, div_ne_zero hc' hc, div_ne_zero hd' hd, funext fun a => ?_,
      funext fun b => ?_,
      funext fun f => ?_⟩
    · have e : c * _ = c' * _ := (h₁.v080867 (.inl a) false).symm.trans (h₃.v080867 (.inl a) false)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hc]
    · have e : d * _ = d' * _ := (h₁.v080867 (.inr b) true).symm.trans (h₃.v080867 (.inr b) true)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hd]
    · rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, div_pow, div_pow, div_mul_div_comm,
        div_mul_eq_mul_div,
        ← h₃.v288850 f, h₁.v288850 f,
          mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hd))]
  let X : w056197 (Sym2 (Fin g) ⊕ Fin g) (v892385 (Fin g) N) (v892385 (Fin g) N)
    (Option (Fin g) → v892385 (Fin g) N)
      {s : w432204 g N // s.v223920} 8 (4 * (g + 1)) :=
    { domain := {ξ | w021954 (w517456 N ξ).1}
      reduced := {ξ | w757441 N (w517456 N ξ)}
      base := fun s ξ a => s.1.w581994 (w517456 N ξ) (.inl a) (.inl (.inl false))
      fibre := fun s ξ b => s.1.w581994 (w517456 N ξ) (.inr b) (.inl (.inl true))
      form := fun s ξ f => n * W s.1 (w517456 N ξ) f ^ 4
      denominator := w175881 g N
      size := fun ξ => w090844 (w517456 N ξ).1
      isOpen := w316001
      isPreconnected := w105603
      w633720 := fun ξ hξ => (w757441.reduced hξ).w499241
      w270036 := fun ξ hξ t ht => w855370 hξ ht
      w102492 := fun s a => ⟨_, by simpa using s.1.w037220 hM (.inl a) false⟩
      w158924 := fun s b => ⟨_, by simpa using s.1.w037220 hM (.inr b) true⟩
      w400264 := fun s f => ⟨_, ex s.1 f⟩
      conjugate := fun s s' ξ hξ => by
        obtain ⟨P, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨Q, k₁, k₃⟩ := s'.2.1 P h₁
        obtain ⟨w005195, rfl⟩ := w490696 hM k₁.1
        exact ⟨w005195, k₁, both h₃ k₃⟩
      reduce := fun s ξ hξ => by
        obtain ⟨P, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨t, Q, k₁, k₂, k₃⟩ := w811406 hM h₂ h₁
        obtain ⟨w005195, rfl⟩ := w490696 hM k₂.reduced.symm
        exact ⟨⟨t, k₁⟩, w005195, k₂, both h₃ k₃⟩
      upper := ⟨N ^ 2 * (4 * g + 8) * w697047 g, w563413 g N,
        {ξ | w619606 N (2 * w697047 g) (w517456 N ξ)}, fun ξ hξ =>
          (hR N hM _ hξ).v863677 w669257,
        fun ξ hξ => w619606.v458770 (mul_ne_zero two_ne_zero w669257) hξ, fun ξ hξ B hB t ht =>
          (hR N hM _ hξ).shift w669257 hB ht,
        fun s ξ hξ => ⟨fun _ => (up s.1 ξ hξ).1 _ _, fun _ => (up s.1 ξ hξ).1 _ _, (up s.1 ξ hξ).2⟩⟩
      lower := fun s ξ hξ => by
        obtain ⟨a, ha⟩ := (w757441.reduced hξ).w801792 hL
        obtain ⟨b, hb⟩ := w757441.w801792 hξ hL
        obtain ⟨a, rfl⟩ := s.1.w088344 a
        obtain ⟨b, rfl⟩ := s.1.w152155 b
        exact ⟨⟨a, ha.trans_eq (w500746 hM _ (w757441.reduced hξ).w499241 a).symm⟩, b,
          hb.trans_eq (w077515 hM s.1 (w517456 N ξ) (.inr b) (.inl (.inl true))).symm⟩
      compact := fun t => by
        obtain ⟨K, k₁, k₂, k₃⟩ := w683259 (g := g) hM t
        exact ⟨_, w550184 hM k₁, fun ξ hξ => k₂ _ hξ, fun ξ hξ h =>
          k₃ _ hξ h⟩
      w232633 := fun s ξ hξ c d v hc hd => by
        have h4 : 4 * N ^ 2 ≠ 0 := by positivity
        simp only [w977163] at hc hd
        refine w041477 hM
          ((w757441.reduced hξ).w271547 hL
          (w433020 v) (c := c) (d := d) (fun b => ?_) fun b => ?_)
        · obtain ⟨a, rfl⟩ := s.1.w088344 b
          exact w167911 h4 (s.1.w033751 (.inl a)) (hc a)
        · obtain ⟨a, rfl⟩ := s.1.w152155 b
          exact w167911 h4 (s.1.w033751 (.inr a)) (hd a) }
  obtain ⟨r, c, hc, hr, low⟩ := w668028 hN
  have two : (g + 2) ^ 2 + 2 * g ≤ w563413 g N := le_trans (by nlinarith [Nat.zero_le (N ^ 2 + N)])
    (show 4 * ((g + 2) * (N ^ 2 + N + 2 + 2 * g + (g + 2) ^ 2)) ≤ _ by unfold w563413; omega)
  have sized : X.v686540 (w563413 g N) :=
    { card := ⟨by omega, by unfold w563413; omega, by unfold w563413; omega, by
        rw [Fintype.card_fun, c₂, Fintype.card_option, Fintype.card_fin, ← pow_mul,
          w563413]; omega, by
        rw [← Nat.card_eq_fintype_card, w563413]; omega⟩
      degree := le_trans (b := g * N ^ 2) (by simp [X, w175881, Finsupp.degree_eq_sum])
        (by unfold w563413; omega)
      base := fun s a => by
        simpa using (s.1.w037220 hM (.inl a) false).mono (B := w563413 g N) (by omega)
      fibre := fun s b => by
        simpa using (s.1.w037220 hM (.inr b) true).mono (B := w563413 g N) (by omega)
      form := fun s f => ex s.1 f
      upper := fun ξ hξ B hB t ht => by
        have k := (hR N hM _ hξ).shift w669257 (le_trans (by unfold w563413; omega) hB) ht
        exact ⟨w619606.v458770 (mul_ne_zero two_ne_zero w669257) k, fun s =>
          ⟨fun _ => (up s.1 _ k).1 _ _, fun _ => (up s.1 _ k).1 _ _, (up s.1 _ k).2⟩⟩ }
  refine ⟨_, _, X, r, _, sized, hr, fun χ hχ => ⟨12 ^ (2 * (g + 1).factorial * g), fun s ξ hξ =>
    ?_⟩,
    ⟨c, hc, fun s ξ hξ => ?_⟩, ⟨o, o₁⟩, n, fun P hP => ?_⟩
  · obtain ⟨a, ha⟩ := s.1.w537560 χ hχ (v422919 4 (1, 0)) ⟨_, sub_zero _⟩
    exact ⟨a, (w500746 hM _ (w757441.reduced hξ).w499241 _).trans_le
      ((w757441.reduced hξ).w085758 ha)⟩
  · obtain ⟨f, hf⟩ := low _ (w757441.reduced hξ)
    obtain ⟨f, rfl⟩ := s.1.w152155.comp_left f
    refine ⟨f, hf.trans ?_⟩
    have e : W s.1 (w517456 N ξ) f =
        (∏ i, s.1.phase (.inr (f i))) * w867325 N (s.1.right ∘ f) (w517456 N ξ) :=
          det_mul_column _ _
    change _ ≤ ‖n * W s.1 (w517456 N ξ) f ^ 4‖
    rw [e, norm_mul, norm_pow, norm_mul, norm_prod, Complex.norm_natCast,
      Finset.prod_eq_one fun i _ => norm_eq_one_of_pow_eq_one (s.1.w033751 _) (by
        positivity), one_mul]
    exact le_mul_of_one_le_left (by
      positivity) (Nat.one_le_cast.2 (hn ▸ Nat.pos_of_ne_zero (pow_ne_zero _ hM)))
  · obtain ⟨ξ, rfl⟩ := w490696 hM hP.1
    refine ⟨ξ, hP, ?_, ?_, ?_⟩ <;> simp only [X, W, o₂] <;> rfl

end w595962

end
