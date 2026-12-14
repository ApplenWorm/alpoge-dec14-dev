import P.M99115
import P.M69146
import P.M95027
import P.M61532

namespace w595962

open w242173.K Matrix w439130.w611278

theorem w552003 :
    w770433 (fun g n => 4 * w054315 g (n + 1)) fun g n M d => w860485 g M (n + 1) * d := by
  refine fun g _ n => ⟨by unfold w054315 w867733 w493923; positivity, fun M hM hd => ?_⟩
  simpa only [Nat.cast_mul, Nat.cast_succ] using w508525 n.succ_ne_zero
    (Nat.le_of_dvd hM ((dvd_mul_left _ _).trans hd)) ((dvd_mul_right _ _).trans hd)

private theorem w420994 {α : Type} [Primcodable α] {B : ℕ → ℕ → ℕ → ℕ} {g n M d : α → ℕ}
    (h : Computable fun x : ℕ × ℕ × ℕ => B x.1 x.2.1 x.2.2) (hg : Computable g) (hn : Computable n) (hM : Computable M)
    (hd : Computable d) : Computable fun x => B (g x) (M x) (n x + 1) * d x :=
  w823596.w686899.mul (h.comp (hg.pair (hM.pair (Computable.succ.comp hn))) :) hd

theorem w436652 : Computable₂ fun g n => 4 * w054315 g (n + 1) := by
  have h := w469738
  generalize w054315 = A at h
  exact w823596.w686899.mul (.const 4) (h.comp .fst (Computable.succ.comp .snd))

theorem w830441 :
    Computable fun x : ℕ × ℕ × ℕ × ℕ => w860485 x.1 x.2.2.1 (x.2.1 + 1) * x.2.2.2 := by
  have h := w993099
  generalize w860485 = B at h
  have a := (@Computable.snd ℕ (ℕ × ℕ) _ _).comp (@Computable.snd ℕ (ℕ × ℕ × ℕ) _ _)
  have k := w420994 h (@Computable.fst ℕ (ℕ × ℕ × ℕ) _ _)
    ((@Computable.fst ℕ (ℕ × ℕ) _ _).comp (@Computable.snd ℕ (ℕ × ℕ × ℕ) _ _))
    ((@Computable.fst ℕ ℕ _ _).comp a) ((@Computable.snd ℕ ℕ _ _).comp a)
  exact k.of_eq fun _ => rfl

theorem w515775 : w576229 fun _ => 4 := by
  refine fun g hg => ⟨four_pos, fun M hM h₄ Ω h L _ _ i y hy => ?_⟩
  obtain ⟨k, hk, alg⟩ := w085417 g hg
  obtain ⟨K, _, _, _, z, rfl, rfl, -⟩ := w321669 hM.ne' h₄ hk.ne' Ω h L i y hy
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨κ, -, hκ⟩ := z.w799957
  have N₀ : ((M * k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (mul_pos hM hk).ne'
  obtain ⟨F, _, _, _, j, w, e, c, hc⟩ := alg (M * k) (mul_pos hM hk) (dvd_mul_left _ _) z.Ω h K z.i
    (fun b => ζ ^ (∑ l, (b.1 l : ℕ) * (b.2 l : ℕ)) * z.y b) ⟨κ, funext fun b => by
      have e : w385834 z.Ω (v749107 b) = κ * z.i (z.y b) := congrFun hκ b
      rw [w360781 h.1, e, Pi.smul_apply, Function.comp, map_mul, map_pow, hζ, smul_eq_mul,
        mul_left_comm, ← zpow_natCast, ← w368857, w855666]
      refine congrArg (fun t => κ * (ex t * z.i (z.y b))) ?_
      rw [Int.cast_natCast]
      simp only [dotProduct, w040329, v749107, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      clear e
      generalize M * k = N at b N₀
      push_cast
      field_simp⟩
  let u (a : Fin M) : Fin (M * k) := ⟨a * k, Nat.mul_lt_mul_of_pos_right a.2 hk⟩
  have hu (b : w529675 (Fin g) M) : v749107 ((u ∘ b.1, u ∘ b.2) : w529675 (Fin g) (M * k)) = v749107 b := by
    have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
    ext l <;> simp [v749107, u, mul_div_mul_right _ _ this]
  refine ⟨F, inferInstance, inferInstance, ((algebraMap K F).comp (algebraMap L K)).toAlgebra, j,
    fun f => w fun o => (u ∘ (f o).1, u ∘ (f o).2), by rw [← e]; rfl, c, funext fun f => Eq.trans ?_ (congrFun hc _)⟩
  simp only [w282201 h, w855666, hu]

end w595962
