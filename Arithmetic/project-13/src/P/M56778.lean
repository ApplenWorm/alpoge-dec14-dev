import P.M23115
import P.M24598

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.w569116
open w357961 w357961.w075803 w903466 w439130.w906888

namespace w221801

variable {p : ℕ} [Fact p.Prime]

theorem w001125 {k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective fun v => (N v : ZMod p)) :
    Function.Injective fun v => w910115 (N v : ZMod p) := by
  intro v v' h
  refine hN ?_
  have h' : algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (N v) =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (N v') := Option.some_injective _ h
  exact (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective h'

theorem w221182 {W : w080701.w630197 p} {k : ℕ} {N : Fin k → ℤ}
    (hN : Function.Injective fun v => (N v : ZMod p)) (u z : Fin k → W.M.F)
    (s : OnePoint (w080701.w702044 p)) :
    dist (v568159 p (fun v => w910115 (N v : ZMod p)) u s) (v568159 p (fun v => w910115 (N v : ZMod p)) z s) ≤
      ∑ v, dist (u v) (z v) := by
  classical
  have hi := w001125 hN
  refine (w080701.w228926 p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hi.injOn]
  simp only [hi.extend_apply]

theorem w362796 [NeZero p] {W : w080701.w630197 p} {n : ℕ} {ζ : w745122 W n}
    {ξ : w672285 W n} {κ : ℝ}
    (hR : w970193 ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    (Z : A → w131897 → ZMod (p ^ n)) {w w' : Matrix σ A (v608917 p)} (a : σ × Fin n → ℝ≥0)
    (w512847 : w369767 (fun ω α => Z α ω))
    (hw : w012146 w) (hw' : w012146 w') : w225675 (ξ Z w a) = w225675 (ξ Z w' a) := by
  have h := hR.gram Z w a a w512847 hw
  have h' := hR.gram Z w' a a w512847 hw'
  rw [w539883.w206583] at h h'
  rw [← h'] at h
  exact (pow_left_inj₀ (w539883.w603083 _) (w539883.w603083 _) two_ne_zero).1 h

end w221801

open w221801 in
theorem w591511 : w221801 := by
  intro p _ _ W n ξ κ ζ hR hE A σ B _ _ _ _ _ Z w a top bot k N u s w512847 hw hinj hI hN hs
  set z : v608917 p → W.M.F := fun t => ξ Z (w771942 top bot t w) a
  set X := w225675 (ξ Z w a)
  have hX : 0 ≤ X := w539883.w603083 _
  have hzs : w225675 (z s) = X :=
    w362796 hR Z a w512847 (w682013.w530675.w698487 hinj s hw) hw
  have hex := hE Z w a top bot k N s w512847 hw hinj hI hN hs
  have hd := w221182 hN u (fun v => z (N v : v608917 p)) (w356867 s)
  have hip := w000746 (z s) (v568159 p (fun v => w910115 (N v : ZMod p)) (fun v => z (N v : v608917 p))
      (w356867 s))
    (v568159 p (fun v => w910115 (N v : ZMod p)) u (w356867 s))
  rw [w044525 (z s), w044525 (z s), hzs, dist_comm] at hip
  have hsum : ∑ v, X * (X - dist (u v) (z (N v : v608917 p))) = k * X ^ 2 - X * ∑ v,
      dist (u v) (z (N v : v608917 p)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul,
      Finset.mul_sum]
    ring
  change ∑ v, X * (X - dist (u v) (z (N v : v608917 p))) - w202788 κ top bot a ≤ _
  rw [hsum]
  have := mul_le_mul_of_nonneg_left hd hX
  unfold w202788 at hex ⊢
  linarith

end w439130.w906888.w565755.w569116

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.w569116
open w357961 w357961.w075803 w903466 w439130.w906888

namespace w846465

theorem w960356 {p : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p} {n : ℕ}
    {ζ : w745122 W n}
    {ξ : w672285 W n} {κ : ℝ} (hR : w970193 ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A]
        [Fintype σ]
    [DecidableEq σ] {Z : A → w131897 → ZMod (p ^ n)} (w512847 : w369767 (fun ω α => Z α ω))
    {w w' : Matrix σ A (v608917 p)}
    (hw : w012146 w) (hw' : w012146 w') (a : σ × Fin n → ℝ≥0) :
    w530770 (ξ Z w' a) (ξ Z w' a) = w225675 (ξ Z w a) ^ 2 := by
  rw [← w206583, hR.gram Z w' a a w512847 hw', hR.gram Z w a a w512847 hw]

theorem w615429 {p : ℕ} [Fact p.Prime] (W : w080701.w630197 p) {k : ℕ}
    {N : Fin k → OnePoint (w080701.w702044 p)} (hN : Function.Injective N) (u : Fin k → W.M.F)
    (c : w904492.w628217 (w904492.w143928.v254319 (w080701.w702044 p) p) W.M) (hc : c.w106031)
    (s : OnePoint (w080701.w702044 p)) :
    ∑ v, c.v748064 (N v) (u v) - c.v201174 ≤ w530770 (v568159 p N u s) (c.v892529 s) := by
  classical
  have hle := (w080701.w518792 p (Finset.univ.image N) (Function.extend N u 0)).le c hc
  rw [w904492.w628217.w943908, Finset.sum_image hN.injOn] at hle
  simp only [hN.extend_apply] at hle
  have w423081 := w904492.w628217.w024730 c (w080701.v090231 p (Finset.univ.image N) (Function.extend N u 0)) s
  rw [w080701.w865830] at w423081
  unfold v568159
  rw [w044525]
  linarith

end w846465

open w846465 in
theorem w962571 : w846465 := by
  intro p _ _ W n ξ κ ζ hR hW A σ B _ _ _ _ _ Z w a top bot k N s w512847 hw hinj hI hN hs
  obtain ⟨c, hc⟩ := hW Z w a top bot k N s w512847 hw hinj hI hN hs
  have hK : Function.Injective (fun v => w910115 (N v : ZMod p)) := fun v v' h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  have key := w615429 W hK (fun v => ξ Z (w771942 top bot (N v : v608917 p) w) a) c hc.fin
      (w356867 s)
  rw [hc.fib] at key
  have w795580 := hc.deg
  simp only [w960356 hR w512847 hw (w682013.w530675.w698487 hinj _ hw), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at w795580
  linarith

end w439130.w906888.w565755.w569116

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.w569116
open w357961 w357961.w075803 w903466 w439130.w906888

namespace w361283

theorem w353751 {σ : Type} {α γ : σ} (h : α ≠ γ) :
    Function.Injective (Sum.elim (fun _ : Unit => α) fun _ : Unit => γ) := by
  rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) hxy
  · rfl
  · exact absurd hxy h
  · exact absurd hxy.symm h
  · rfl

section w065918

variable {p : ℕ} [Fact p.Prime] {A σ B : Type} [DecidableEq σ] [Fintype B] {top bot : B → σ}

theorem w831119 {R : Type} [AddCommMonoid R] (hinj : Function.Injective (Sum.elim top bot))
    (β : B) (f : B → R) :
    (∑ β', if top β' = top β then f β' else 0) = f β := by
  rw [Finset.sum_eq_single β]
  · simp
  · intro β' _ w713276
    have h : top β' ≠ top β := fun h => w713276 (Sum.inl_injective (@hinj (.inl β') (.inl β) h))
    simp [h]
  · simp

theorem w415501 (hinj : Function.Injective (Sum.elim top bot)) (β : B) (t : v608917 p)
    (w : Matrix σ A (v608917 p)) (α : σ) (hα : α = top β ∨ α = bot β) :
    w771942 top bot t w α = w470101 (top β) (bot β) t w α := by
  have hsep : ∀ β', top β' ≠ bot β := fun β' h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h)
  funext l
  rcases hα with rfl | rfl
  · simp only [w771942, w470101, w831119 hinj β]
    simp
  · simp [w771942, w470101, hsep]

theorem w273340 (hinj : Function.Injective (Sum.elim top bot)) (β : B) (t' u : v608917 p)
    (w : Matrix σ A (v608917 p)) (α : σ) (hα : α = top β ∨ α = bot β) :
    w470101 (top β) (bot β) (t' - u) (w771942 top bot u w) α =
        w470101 (top β) (bot β) t' w α := by
  have hsep : ∀ β β', top β' ≠ bot β := fun β β' h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h)
  funext l
  rcases hα with rfl | rfl
  · simp only [w771942, w470101, w831119 hinj β]
    simp [hsep]
    ring
  · simp [w771942, w470101, hsep]

end w065918

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p} {n : ℕ} {ζ : w745122 W n}
  {ξ : w672285 W n}
  {κ : ℝ} {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] {Z : A → w131897 → ZMod (p ^ n)}

theorem w620477 (hr : w970193 ζ ξ κ) (w512847 : w369767 (fun ω α => Z α ω)) (S : σ → Prop)
    [DecidablePred S]
    {M M' : Matrix σ A (v608917 p)} (hM : w012146 M) (hM' : w012146 M') (hMM' : ∀ α, S α → M α = M' α)
    {a : σ × Fin n → ℝ≥0} (ha : ∀ x, ¬ S x.1 → a x = 0) : ξ Z M a = ξ Z M' a := by
  have hs : ∀ q : σ × Fin n, q.1 ∉ Set.range (Function.Embedding.subtype S) → a q = 0 := fun q hq =>
    ha q fun h => hq ⟨⟨q.1, h⟩, rfl⟩
  rw [hr.sub Z M (Function.Embedding.subtype S) a w512847 hM hs,
      hr.sub Z M' (Function.Embedding.subtype S) a w512847 hM' hs]
  congr 1
  funext i l
  exact congrFun (hMM' i.1 i.2) l

end w361283

end w439130.w906888.w565755.w569116

end

end
