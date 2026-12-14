import P.M29530

noncomputable section
namespace w439130.w906888.w042895.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w906888
open w439130.w000119 (w699512 w579027)

namespace w094525

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem w360134 (θ : WittVector p K) (e : ℕ) (y : w667447 r) (L U : WittVector p (v129527 K (w049505 r m)))
    (Q : v129527 K (w158898 2 (m + 1))) :
    ev K (w158898 3 (m + 1)) ![L, w317477 p (w049505 r m) K y, U] (ev K (w158898 2 (m + 1)) (w699512 p K m θ e) Q) =
      ev K (w158898 2 (m + 1)) ![L, WittVector.map C θ * L + w317477 p (w049505 r m) K y ^ e * U] Q := by
  set φ := ev K (w158898 3 (m + 1)) ![L, w317477 p (w049505 r m) K y, U]
  have h : ∀ l, WittVector.truncate (m + 1) (WittVector.map (φ : v129527 K (w158898 3 (m + 1)) →+* v129527 K (w049505 r m))
      (w317477 p (w158898 3 (m + 1)) K l)) = WittVector.truncate (m + 1) (![L, w317477 p (w049505 r m) K y, U] l) :=
    fun l => w920867 (dep := w158898 3 (m + 1)) _ l
  have hC : WittVector.map (φ : v129527 K (w158898 3 (m + 1)) →+* v129527 K (w049505 r m)) (WittVector.map C θ) =
      WittVector.map C θ := by
    ext j
    simp [WittVector.map_coeff, φ, ev]
  rw [w968919]
  refine DFunLike.congr_fun (w480998 fun l => ?_) Q
  fin_cases l
  · simpa [w699512, w300491.map] using h 0
  · have h0 : WittVector.truncate (m + 1) (WittVector.map (φ : v129527 K (w158898 3 (m + 1)) →+* v129527 K (w049505 r m))
        (w317477 p (w158898 3 (m + 1)) K 0)) = WittVector.truncate (m + 1) L := h 0
    have h1 : WittVector.truncate (m + 1) (WittVector.map (φ : v129527 K (w158898 3 (m + 1)) →+* v129527 K (w049505 r m))
        (w317477 p (w158898 3 (m + 1)) K 1)) = WittVector.truncate (m + 1) (w317477 p (w049505 r m) K y) := h 1
    have h2 : WittVector.truncate (m + 1) (WittVector.map (φ : v129527 K (w158898 3 (m + 1)) →+* v129527 K (w049505 r m))
        (w317477 p (w158898 3 (m + 1)) K 2)) = WittVector.truncate (m + 1) U := h 2
    show WittVector.truncate (m + 1) (WittVector.map (φ : v129527 K (w158898 3 (m + 1)) →+* v129527 K (w049505 r m))
        (WittVector.map C θ * w317477 p (w158898 3 (m + 1)) K 0 +
          w317477 p (w158898 3 (m + 1)) K 1 ^ e * w317477 p (w158898 3 (m + 1)) K 2)) =
      WittVector.truncate (m + 1) (WittVector.map C θ * L + w317477 p (w049505 r m) K y ^ e * U)
    simp only [map_add, map_mul, map_pow, hC, h0, h1, h2]

theorem w686277 (y : w667447 r) (L U : WittVector p (v129527 K (w049505 r m))) {N : ℕ} {s : ℝ}
    {Q : v129527 K (w158898 3 (m + 1))} (hQ : Q ∈ w755000 p K m s) (hs : (N : ℝ) ≤ s) :
    w569591 p K r m y ^ N ∣ ev K (w158898 3 (m + 1)) ![L, w317477 p (w049505 r m) K y, U] Q := by
  have hb : w569591 p K r m y ^ N = (w317477 p (w049505 r m) K y).coeff 0 ^ (p ^ m * N) := by
    rw [w569591, w199037, aeval_X, pow_mul]
    rfl
  rw [hb, ← Q.support_sum_monomial_coeff, map_sum]
  refine Finset.dvd_sum fun a ha => ?_
  have hN : p ^ m * N ≤ a (v514491 m) := by
    have h : s ≤ (a (v514491 m) : ℝ) / (p : ℝ) ^ m := (mem_restrictSupport_iff K).1 hQ ha
    have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have h' : (N : ℝ) * (p : ℝ) ^ m ≤ a (v514491 m) := (le_div_iff₀ hp).1 (hs.trans h)
    rw [mul_comm]
    exact_mod_cast h'
  rw [ev, aeval_monomial]
  refine Dvd.dvd.mul_left ((pow_dvd_pow _ hN).trans ?_) _
  by_cases h0 : a (v514491 m) = 0
  · simp [h0]
  · exact Finset.dvd_prod_of_mem (fun v => ((![L, w317477 p (w049505 r m) K y, U] v.1.1).coeff v.1.2) ^ a v)
      (Finsupp.mem_support_iff.2 h0)

end w094525

theorem w947786 : w094525 := by
  intro p _ K _ r m θ e g P I y L U N hP hN _
  have hQ : ev K _ (w699512 p K m θ e) (D p K I P) ∈ w755000 p K m (g - (e + m + 1) * v957260 p 1 I) :=
    (Submodule.mem_iInf _).1 hP I
  obtain ⟨R, hR⟩ := w094525.w686277 y L U hQ hN
  exact ⟨R, by rw [← w094525.w360134, hR]⟩

end w439130.w906888.w042895.w851393
