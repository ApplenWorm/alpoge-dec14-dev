module

public import P.M33027
public import P.M86766

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 w080701

variable {A : v746865} {k : ℕ}

theorem w212713 (e : ℕ) : w837720 ℚ (w904492.v724479 ℤ e 0) = w904492.w781849 ((0 : ℚ), (1 : ℚ)) e := by
  ext u j
  by_cases h : (j : ℕ) = 0
  · simp [w904492.v724479, w904492.w781849, h]
  · simp [w904492.v724479, w904492.w781849, h, zero_pow h]

theorem w683103 (E : v746865.w494126 A k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) : A.v968609 (w868010 E s n e) :=
  v746865.w259242 fun v => v746865.w807091 _ (v746865.w739496 fun _ => (E.fin v).2 _)

theorem w101022 (d : v622112 A) (E : v746865.w494126 A k) (h₀ : E.w932892 (0, 1)) {s : Fin k → ℕ}
    {W : ℤ → A.M.Sub Unit} (hW : w827872 E s W) {N : ℕ} (hN : ∀ v, w904492.w327685 (E.z v) (N * s v)) (t : ℕ) :
    d.deg (w868010 E s ((N : ℤ) - t) (3 * ∑ v, s v + 1)) -
        ((3 * ∑ v, s v + 1 : ℕ) : ℝ) * (1 + (Nat.clog 2 (3 * ∑ v, s v + 1) : ℝ)) * Real.log 2 ≤
      ∑ i ∈ Finset.range (∑ v, s v),
          d.deg ((E.v892529 (0, 1)).step ((((N : ℤ) - t - 3) * (∑ v, s v : ℕ) + i : ℤ) : ℝ)) +
        d.deg (w868010 E s ((N : ℤ) - t) (2 * ∑ v, s v + 1)) := by
  set sg := ∑ v, s v with hsg
  have key := w283110 d (q := sg) (r := 3 * sg + 1) (by omega)
    (w683103 E s ((N : ℤ) - t) (3 * sg + 1))
  have htail := w099942 E h₀ s ((N : ℤ) - t) (e := 3 * sg + 1) (i := sg) (by omega)
  have h3 : 3 * sg + 1 - sg = 2 * sg + 1 := by omega
  have w795580 : d.deg (w067366 sg (w868010 E s ((N : ℤ) - t) (3 * sg + 1))) =
      d.deg (w868010 E s ((N : ℤ) - t) (2 * sg + 1)) := by
    rw [htail, h3]
  have hgr : ∀ i ∈ Finset.range sg, d.deg (w888118 i (w868010 E s ((N : ℤ) - t) (3 * sg + 1))) =
      d.deg ((E.v892529 (0, 1)).step ((((N : ℤ) - t - 3) * (sg : ℕ) + i : ℤ) : ℝ)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hte := w099942 E h₀ s ((N : ℤ) - t) (e := 3 * sg + 1) (i := i) (by omega)
    have w000881 := w536866 E h₀ hW hN t (e := 3 * sg + 1 - i) (by omega)
    simp only [w888118, v746865.w373349, hte, w212713, w000881]
    congr 2
    simp only [← hsg]
    push_cast [Nat.cast_sub (show i ≤ 3 * sg + 1 by omega)]
    ring
  rw [w795580, Finset.sum_congr rfl hgr] at key
  push_cast at key ⊢
  linarith

end w883580
