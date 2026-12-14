module

public import P.M57892
public import P.M56977

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 w080701 w668045

theorem w910033 {A : v746865} {k : ℕ} (hk : 1 ≤ k) (E : v746865.w494126 A k) (h₀ : E.w932892 (0, 1)) {s : Fin k → ℕ}
    {W : ℤ → A.M.Sub Unit} (hW : w827872 E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) :
    ∃ w141995 : Matrix (Fin (e + ∑ v, s v)) (Fin e ⊕ (Σ v, Fin (s v))) ℤ, Function.Injective w141995.mulVec ∧
      w027489 (w837720 ℚ w141995) ((2 * E.H) ^ (e + ∑ v, s v - 1)) ∧
      v746865.w373349 w141995 (v746865.w550236 (w868010 E s n e)
        (w904492.w264436 fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2))) =
        w868010 E s (n + 1) (e + ∑ v, s v) := by
  exact ⟨w375952 E s e, w258358 E h₀ he, w141972 E hk he, w943095 E h₀ hW n he⟩

theorem w170532 {A : v746865} {k : ℕ} (E : v746865.w494126 A k) (h₀ : E.w932892 (0, 1)) {s : Fin k → ℕ}
    {W : ℤ → A.M.Sub Unit} (hW : w827872 E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) :
    v747052.Sub.map (w904492.w781849 ((0 : ℚ), (1 : ℚ)) (e + ∑ v, s v)) (w868010 E s (n + 1) (e + ∑ v, s v)) =
      v747052.Sub.map (w904492.w781849 ((0 : ℚ), (1 : ℚ)) e) (w868010 E s n e) := by
  have he0 : 0 < e := by omega
  have w595136 : 0 < e + ∑ v, s v := by omega
  have hc := w169942 E h₀ (s := s)
  apply le_antisymm
  · rw [← w943095 E h₀ hW n he, v746865.w373349, v747052.Sub.v708928, v747052.Sub.w122697, v747052.Sub.v186788]
    intro z hz
    rw [v747052.Sub.w509559] at hz
    rw [v747052.Sub.v205885, w963817, w900756, map_add, map_sum]
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun p _ => ?_)
    · rw [w162002 w595136, w988503 _ he0 w595136]
      refine v747052.Sub.v501117.2 ⟨(w882052 E s).coeff 0 • (fun j => z (Sum.inl j)),
        Submodule.smul_mem _ _ hz.1, ?_⟩
      rw [map_smul, w162002 he0]
      funext u
      simp
    · have hy := w638147 E hW n p ((w904492.w380618 _ _).1 hz.2 p)
      have hm := Submodule.smul_mem _ ((w429289 s e (w390915 E) p).coeff 0) (v747052.Sub.v186788.1 (w349133 E h₀ hW n he) hy)
      rw [w162002 w595136]
      convert hm using 1
      funext u
      simp [w040808]
  · rw [v747052.Sub.w122697, v747052.Sub.v186788]
    intro x hx
    rw [v747052.Sub.v205885]
    have h1 := hx
    rw [← w680995 E s n e] at h1
    refine v747052.Sub.v501117.2 ⟨((w882052 E s).coeff 0)⁻¹ • v089970 A.M.W (w904492.w165934 (w882052 E s) e (e + ∑ v, s v)) x,
      Submodule.smul_mem _ _ (v747052.Sub.v205885.1 h1), ?_⟩
    rw [map_smul, w162002 w595136, w162002 he0, w988503 _ he0 w595136]
    funext u
    simp [smul_smul, inv_mul_cancel₀ hc]

end w883580
