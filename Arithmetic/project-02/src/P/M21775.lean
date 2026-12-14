import P.M21367
import P.M43982

noncomputable section
namespace w439130.Flat.One
open w357961 w357961.w560388.w846893 MvPolynomial NumberField v896959 w439130.w906888
open w439130.w000119
open w439130.w000119.w851393 (w293803)

namespace w154991

abbrev w651650 (ι : Type) (m : ℕ) : ι → ℕ := fun _ => m + 1

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ}

theorem w360134 (θ : WittVector p K) (e : ℕ) (y : ι) (L U : WittVector p (v129527 K (w651650 ι m)))
    (Q : v129527 K (w158898 2 (m + 1))) :
    ev K (w158898 3 (m + 1)) ![L, w317477 p (w651650 ι m) K y, U] (ev K (w158898 2 (m + 1)) (w699512 p K m θ e) Q) =
      ev K (w158898 2 (m + 1)) ![L, WittVector.map C θ * L + w317477 p (w651650 ι m) K y ^ e * U] Q := by
  set φ := ev K (w158898 3 (m + 1)) ![L, w317477 p (w651650 ι m) K y, U]
  have h : ∀ l, WittVector.truncate (m + 1) (WittVector.map (φ : v129527 K (w158898 3 (m + 1)) →+* v129527 K (w651650 ι m))
      (w317477 p (w158898 3 (m + 1)) K l)) = WittVector.truncate (m + 1) (![L, w317477 p (w651650 ι m) K y, U] l) :=
    fun l => w920867 (dep := w158898 3 (m + 1)) _ l
  have hC : WittVector.map (φ : v129527 K (w158898 3 (m + 1)) →+* v129527 K (w651650 ι m)) (WittVector.map C θ) =
      WittVector.map C θ := by
    ext j
    simp [WittVector.map_coeff, φ, ev]
  rw [w968919]
  refine DFunLike.congr_fun (w480998 fun l => ?_) Q
  fin_cases l
  · simpa [w699512, w300491.map] using h 0
  · have h0 : WittVector.truncate (m + 1) (WittVector.map (φ : v129527 K (w158898 3 (m + 1)) →+* v129527 K (w651650 ι m))
        (w317477 p (w158898 3 (m + 1)) K 0)) = WittVector.truncate (m + 1) L := h 0
    have h1 : WittVector.truncate (m + 1) (WittVector.map (φ : v129527 K (w158898 3 (m + 1)) →+* v129527 K (w651650 ι m))
        (w317477 p (w158898 3 (m + 1)) K 1)) = WittVector.truncate (m + 1) (w317477 p (w651650 ι m) K y) := h 1
    have h2 : WittVector.truncate (m + 1) (WittVector.map (φ : v129527 K (w158898 3 (m + 1)) →+* v129527 K (w651650 ι m))
        (w317477 p (w158898 3 (m + 1)) K 2)) = WittVector.truncate (m + 1) U := h 2
    show WittVector.truncate (m + 1) (WittVector.map (φ : v129527 K (w158898 3 (m + 1)) →+* v129527 K (w651650 ι m))
        (WittVector.map C θ * w317477 p (w158898 3 (m + 1)) K 0 +
          w317477 p (w158898 3 (m + 1)) K 1 ^ e * w317477 p (w158898 3 (m + 1)) K 2)) =
      WittVector.truncate (m + 1) (WittVector.map C θ * L + w317477 p (w651650 ι m) K y ^ e * U)
    simp only [map_add, map_mul, map_pow, hC, h0, h1, h2]

theorem w214576 (y : ι) (L U : WittVector p (v129527 K (w651650 ι m))) {N : ℕ} {s : ℝ}
    {Q : v129527 K (w158898 3 (m + 1))} (hQ : Q ∈ w755000 p K m s) (hs : (N : ℝ) ≤ s) :
    w199037 p (w651650 ι m) K (X y) ^ N ∣ ev K (w158898 3 (m + 1)) ![L, w317477 p (w651650 ι m) K y, U] Q := by
  have hb : w199037 p (w651650 ι m) K (X y) ^ N = (w317477 p (w651650 ι m) K y).coeff 0 ^ (p ^ m * N) := by
    rw [w199037, aeval_X, pow_mul]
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
  · exact Finset.dvd_prod_of_mem (fun v => ((![L, w317477 p (w651650 ι m) K y, U] v.1.1).coeff v.1.2) ^ a v)
      (Finsupp.mem_support_iff.2 h0)

theorem w807559 (θ : WittVector p K) (e : ℕ) (g : ℝ) (P : v129527 K (w158898 2 (m + 1))) (y : ι)
    (L U : WittVector p (v129527 K (w651650 ι m))) (E' : w300491 p (Fin 2) (v129527 K (w651650 ι m))) (N : ℕ)
    (hP : P ∈ w579027 p K m θ e g) (hN : (N : ℝ) ≤ g - (e + m + 1)) :
    ∃ R, w293803 p K m P ![L, WittVector.map C θ * L + w317477 p (w651650 ι m) K y ^ e * U] E' =
      w199037 p (w651650 ι m) K (X y) ^ N * R := by
  have key : ∀ I ∈ (w073250 p (w158898 2 (m + 1)) K P).support.filter (fun I => v957260 p 1 I < 1),
      ∃ R : v129527 K (w651650 ι m), ev K (w158898 2 (m + 1))
        ![L, WittVector.map C θ * L + w317477 p (w651650 ι m) K y ^ e * U] (D p K I P) =
          w199037 p (w651650 ι m) K (X y) ^ N * R := by
    intro I hI
    have hlt := (Finset.mem_filter.1 hI).2
    have h0 : 0 ≤ v957260 p 1 I := w073840 (p := p) (fun _ => zero_le_one) I
    have hQ : ev K _ (w699512 p K m θ e) (D p K I P) ∈ w755000 p K m (g - (e + m + 1) * v957260 p 1 I) :=
      (Submodule.mem_iInf _).1 hP I
    have hN' : (N : ℝ) ≤ g - (e + m + 1) * v957260 p 1 I := by
      have : ((e : ℝ) + m + 1) * v957260 p 1 I ≤ (e + m + 1) := by
        have : (0 : ℝ) ≤ e + m + 1 := by positivity
        nlinarith
      linarith
    obtain ⟨R, hR⟩ := w214576 y L U hQ hN'
    exact ⟨R, by rw [← w360134, hR]⟩
  choose R hR using key
  classical
  refine ⟨∑ I ∈ (w073250 p (w158898 2 (m + 1)) K P).support.filter (fun I => v957260 p 1 I < 1),
    (if hI : I ∈ (w073250 p (w158898 2 (m + 1)) K P).support.filter (fun I => v957260 p 1 I < 1) then R I hI else 0) *
      ev K (w158898 2 (m + 1)) E' (monomial I 1), ?_⟩
  rw [w293803, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  simp only [hI, ↓reduceDIte]
  rw [hR I hI, mul_assoc]

end w154991
end w439130.Flat.One
