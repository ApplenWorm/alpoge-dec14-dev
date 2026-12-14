module
public import P.M30960

@[expose] public section

noncomputable section
namespace w387988.w607049
open MvPolynomial

theorem w282032 {ι T F α : Type} [Field F] [Fintype α] {x : ι → F}
    {w : ι → MvPowerSeries T F} {c g : α → MvPowerSeries T F}
    (hc : ∀ a, w078076 x w (c a)) (hg : ∀ a, w078076 x w (g a)) :
    w078076 x w (∑ a, c a * g a) :=
  w531138.1 <| Subalgebra.sum_mem _ fun a _ =>
    Subalgebra.mul_mem _ (w531138.2 (hc a)) (w531138.2 (hg a))

theorem w818307 {ι T F k σ : Type} [Field F] [Field k] [Algebra k F] {x : ι → F}
    {w : ι → MvPowerSeries T F} (v : σ → ι) (p : MvPolynomial σ k) :
    w078076 x w (aeval (fun s => w (v s)) p) := by
  have h : aeval (fun s => w (v s)) p =
      aeval w (MvPolynomial.map (algebraMap k F) (rename v p)) := by
    rw [aeval_map_algebraMap, aeval_rename]
    rfl
  rw [h]
  exact ⟨MvPolynomial.map (algebraMap k F) (rename v p), 1, by simp, by simp⟩

end w387988.w607049
