module
public import P.M01257
public import P.M58930

@[expose] public section

open Polynomial Matrix
noncomputable section
namespace w357961.w080701.w011453
variable {k k' : Type} [Field k] [Field k'] (φ : k →+* k') {ι : Type}
theorem w165818 (l : OnePoint k) (x y : k[X]) :
    w465446 (l.map φ) (x.map φ) (y.map φ) = (w465446 l x y).map φ := by
  cases l <;> simp [w465446, Polynomial.map_sub]
theorem w165177 (b : OnePoint k) (D : ℕ) (q : k[X]) :
    w698702 (b.map φ) D (q.map φ) = w698702 b D q := by
  cases b <;> simp [w698702, ← eq_rootMultiplicity_map φ.injective]
theorem w436064 {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D : ℕ} {x y : k[X]}
    (h : w590808 n N b l D x y) :
    w590808 n N (fun v => (b v).map φ) (fun v => (l v).map φ) D (x.map φ) (y.map φ) := by
  refine ⟨by simpa using h.1, by simpa using h.2.1, fun v w573381 => ?_⟩
  rw [w165818, w165177, Polynomial.map_eq_zero]
  exact h.2.2 v w573381
theorem w420621 (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    w630136 n N (fun v => (b v).map φ) = (w630136 n N b).map φ := by
  rw [w630136, w630136, Polynomial.map_prod]
  exact Finset.prod_congr rfl fun v _ => by cases b v <;> simp
theorem w413183 {n : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g : k[X]}
    (h : w912014 (fun v => 2 * n v) N f g) {f' g' : k'[X]} (h' : IsCoprime f' g') :
    w057002 (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) f' g' ≤
      w203314 (fun v => 2 * n v) N f g := by
  obtain ⟨G, x, y, x', y', hG, hs, hs', hd⟩ :=
    w097415 n N (id : OnePoint k → OnePoint k) id (Set.injOn_id _)
  obtain ⟨f₀, g₀, h₀, h₀'⟩ := w686564 (fun v => 2 * n v) (fun v => even_two_mul _) N
  have hle := h.2 f₀ g₀ h₀.1
  have hk := w567745 (Set.injOn_id _) hG hs hs' hd h.1
  have e1 : f * y = g * x → w203314 (fun v => 2 * n v) N f g = 2 * G := hk.1
  have e2 : f * y ≠ g * x → w203314 (fun v => 2 * n v) N f g ≤ -(2 * G) := hk.2
  have hinj : Set.InjOn (fun v : OnePoint k => v.map φ) N :=
    fun u _ v _ e => Option.map_injective φ.injective e
  have hd' : x.map φ * y'.map φ - y.map φ * x'.map φ = w630136 n N (fun v => (id v).map φ) := by
    rw [w420621, ← hd, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul]
  have hk' := w567745 hinj hG (w436064 φ hs) (w436064 φ hs') hd' h'
  have w694113 : f' * y.map φ = g' * x.map φ →
      w057002 (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) f' g' = 2 * G := hk'.1
  have w033666 : f' * y.map φ ≠ g' * x.map φ →
      w057002 (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) f' g' ≤ -(2 * G) := hk'.2
  by_cases e : f * y = g * x <;> by_cases e' : f' * y.map φ = g' * x.map φ
  all_goals first | have := e1 e | have := e2 e
  all_goals first | have := w694113 e' | have := w033666 e'
  all_goals omega
theorem w298427 (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    w057002 (fun v => a (N.equivFin.symm v)) Finset.univ (fun v => b (N.equivFin.symm v))
      (fun v => l (N.equivFin.symm v)) f g = w057002 a N b l f g := by
  rw [w057002, w057002, Equiv.sum_comp N.equivFin.symm fun v : N => w161648 (a v) (b v) (l v) f g,
    Finset.sum_coe_sort N fun v => w161648 (a v) (b v) (l v) f g]
variable [DecidableEq k']
theorem w229618 [Finite k] [Infinite k'] : ∃ (γ : GL (Fin 2) k') (b : OnePoint k → k'),
    ∀ v, γ • (b v : OnePoint k') = v.map φ := by
  obtain ⟨c, hc⟩ : ∃ c : k', ∀ a, φ a - c ≠ 0 := by
    by_contra! h
    have : Finite k' := Finite.of_surjective φ fun c => (h c).imp fun a e => (sub_eq_zero.1 e)
    exact not_finite k'
  refine ⟨GeneralLinearGroup.mkOfDetNeZero !![c, 1; 1, 0] (by simp),
    fun v => v.elim 0 fun a => (φ a - c)⁻¹, fun v => ?_⟩
  cases v with
  | infty => simp [OnePoint.smul_some_eq_ite]
  | coe a =>
    simp [OnePoint.smul_some_eq_ite, hc a]
    linear_combination c * mul_inv_cancel₀ (hc a)
theorem w050913 {n : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g : k[X]}
    (h : w912014 (fun v => 2 * n v) N f g) (γ : GL (Fin 2) k') (b : OnePoint k → OnePoint k')
    (hb : ∀ v, γ • b v = v.map φ) : ∃ F G : k'[X], IsCoprime F G ∧
      w057002 (fun v => 2 * n v) N b (fun v => v.map φ) F G = w203314 (fun v => 2 * n v) N f g ∧
      (∀ s, w689577 F G (b s) = (w689577 f g s).map φ) ∧
      ∀ F' G', IsCoprime F' G' →
        w057002 (fun v => 2 * n v) N b (fun v => v.map φ) F' G' ≤
          w203314 (fun v => 2 * n v) N f g := by
  obtain ⟨w428092, w107972⟩ := w432981 φ (fun v => 2 * n v) N id id f g
  have hc : IsCoprime (f.map φ) (g.map φ) := by simpa using h.1.map (mapRingHom φ)
  obtain ⟨hcop, w328243, hlv⟩ :=
    w106976 γ (fun v => 2 * n v) N b (fun v : OnePoint k => v.map φ) hc
  refine ⟨_, _, hcop, ?_, fun s => by rw [hlv, hb]; exact w107972 s, fun F' G' hFG => ?_⟩
  · rw [w328243, show (fun v => γ • b v) = fun v : OnePoint k => v.map φ from funext hb]
    exact w428092
  obtain ⟨w627120, w427851, -⟩ := w106976 γ⁻¹ (fun v => 2 * n v) N
    (fun v : OnePoint k => v.map φ) (fun v => v.map φ) hFG
  rw [show (fun v : OnePoint k => γ⁻¹ • v.map φ) = b from
    funext fun v => by rw [← hb, inv_smul_smul]] at w427851
  rw [← w427851]
  exact w413183 φ h w627120

end w357961.w080701.w011453
