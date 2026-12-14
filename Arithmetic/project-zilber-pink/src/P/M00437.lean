import P.M78153
set_option autoImplicit false
noncomputable section
namespace w581521.w438664.w442963
open Matrix Filter MvPowerSeries w380013 w380013.w559729

theorem w317373 {n l : ℕ} {H : w692049.w555103 n l} {μ} {A : Type} [CommRing A] (G : w161820 H μ A) {h W : w295602 n A} (e : h = G.h) {Y : w427199 n A}
    (lo : w135607 H μ ⊤ W) (f : w925180 H μ (Y * ex H W)) {a} (w : H.wt a ⬝ᵥ μ = -1) :
    W a = -(∑ b, Y a b * h b + ∑ b, (Y a b - (1 : w427199 n A) a b) * W b) := by
  have z : ((Y * ex H W) *ᵥ G.h) a = 0 := Finset.sum_eq_zero (s := Finset.univ) (f := fun b => (Y * ex H W) a b * G.h b)
    fun b _ => by
      by_cases y : G.h b = 0
      · rw [y, mul_zero]
      · exact mul_eq_zero_of_left (f a b (by rw [w, show H.wt b = 0 from G.w337343 b y]; simp)) _
  rw [← mulVec_mulVec, G.w587601 lo, mulVec_add, ← e, Pi.add_apply] at z
  show _ = -((Y *ᵥ h) a + ((Y - 1) *ᵥ W) a)
  rw [sub_mulVec, one_mulVec, Pi.sub_apply]
  linear_combination z

theorem w500984 : w018287 := fun D C s K N g d J _ => by
  let ι := {z : ℝ × (g.R →+* ℂ) × (g.R →+* MvPowerSeries (Fin d) ℂ) × w295602 s.s.N (MvPowerSeries (Fin d) ℂ) // 2 ≤ z.1 ∧
    (∀ a, z.2.1 (g.o a) = (a : K)) ∧ w651995 (d := d) s g z.2.1 z.2.2.1 z.2.2.2 ∧
    ∀ j (ν : _ →₀ ℕ), ν.degree ≤ J → w630828 z.1 ((z.2.2.1 (g.f j)).coeff ν)}
  have hX : ∀ i : ι, 2 ≤ i.1.1 := fun i => i.2.1
  suffices h : w915289 (w861890 (Fin d) (w387038 hX) (J + 1)) fun i => i.1.2.2.2 by
    haveI := (Finsupp.finite_of_degree_le (σ := Fin d) J).to_subtype
    obtain ⟨c, hc⟩ := w405995 hX (fun z : Fin s.s.N × {ν : Fin d →₀ ℕ | ν.degree ≤ J} => co z.2.1 fun i => i.1.2.2.2 z.1)
      fun z => h _ _ (Nat.lt_succ_of_le z.2.2)
    exact ⟨c, fun X x ψ W a b e f i ν l => hc (i, ⟨ν, l⟩) ⟨(X, x, ψ, W), a, b, e, f⟩⟩
  obtain ⟨h, h1, h2⟩ := g.eta
  let Ψ : g.R →+* ι → MvPowerSeries (Fin d) ℂ := RingHom.pi fun i => i.1.2.2.1
  have a1 : Set.range g.o ∪ Set.range g.f ⊆ (w861890 (Fin d) (w387038 hX) (J + 1)).comap Ψ := by
    rintro _ (⟨a, rfl⟩ | ⟨j, rfl⟩)
    · rw [SetLike.mem_coe, Subring.mem_comap, show Ψ (g.o a) = fun _ => .C ((a : K) : ℂ) from
        funext fun i => (i.2.2.2.1.pt.2 a).trans (congrArg _ (i.2.2.1 a))]
      exact w364815 (w513202 hX (a.isIntegral_coe.map (algebraMap K ℂ).toIntAlgHom).isAlgebraic)
    · exact fun ν e => ⟨1, fun i => by rw [pow_one]; exact i.2.2.2.2 j ν (Nat.le_of_lt_succ e)⟩
  have a2 := w897276 hX h2 (fun i => i.1.2.2.1) (J + 1) fun r => (Subring.closure_le (t := (w861890 (Fin d) (w387038 hX) (J + 1)).comap Ψ)).2 (Set.insert_subset
    (w956967 hX (a := Ψ h) (b := Ψ h⁻¹.1) (Subring.closure_le.2 a1 h1) (by rw [← map_mul, h.mul_inv, map_one])) a1) r.2
  choose Y w590009 w916073 w824680 using fun i : ι => i.2.2.2.1.w064944
  have w279962 : ∀ a b, co 0 (fun i => Y i a b) = fun _ => (1 : w427199 _ ℂ) a b := fun a b => funext fun i => congrFun₂ (w590009 i) a b
  have hY : ∀ k ≤ J + 1, w936480 (w861890 (Fin d) (w387038 hX) k) Y := fun k => by
    induction k with
    | zero => exact fun _ _ _ _ e => absurd e (Nat.not_lt_zero _)
    | succ k ih =>
      refine fun e a b => w730829 (fun _ => w424559 hX) (w279962 a b ▸ w438905 a b) fun j => ?_
      rw [show (fun i => pderiv j (Y i a b)) = _ from funext fun i => congrFun₂ (w824680 i (pderiv j)) a b]
      refine w936480.mul (w915289.ad fun c => ?_) (ih (by omega)) a b
      simp only [Finset.sum_apply]
      exact w464789 fun l => mul_mem (w612688 j (w182234 e (a2 _))) (w182234 (by omega) (a2 _))
  let τ : ℚ →+* MvPowerSeries (Fin d) ℂ := MvPowerSeries.C.comp (algebraMap ℚ ℂ)
  have G := (w268486 s).map τ
  suffices h : ∀ k ≤ J + 1, w915289 (w861890 (Fin d) (w387038 hX) k) fun i => i.1.2.2.2 from h _ le_rfl
  intro k
  induction k with
  | zero => exact fun _ _ _ e => absurd e (Nat.not_lt_zero _)
  | succ k ih =>
    intro e a
    by_cases w : s.H.wt a ⬝ᵥ s.μ = -1
    swap
    · rw [show (fun i : ι => i.1.2.2.2 a) = 0 from funext fun i => by_contra fun z => w (i.2.2.2.1.low.1 a z).1]
      exact zero_mem _
    have := neg_mem (add_mem (w464789 fun b => mul_mem (hY _ e a b) (w364815 (w513202 hX (w362177 ((w268486 s).h b)))))
      (w464789 fun b => w908567 (sub_mem (hY _ e a b) (w438905 a b)) (by
        rw [map_sub, w279962, sub_eq_zero]
        exact funext fun i => by simp [co, one_apply, apply_ite]) (ih (by omega) b)))
    rw [show (fun i : ι => i.1.2.2.2 a) = _ from funext fun i => w317373 G ((w268486 s).w487169 τ G) i.2.2.2.1.low.1 (w916073 i) w]
    exact this

end w581521.w438664.w442963
