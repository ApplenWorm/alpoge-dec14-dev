import P.M17918
import P.M15359
import P.M10635
set_option autoImplicit false

namespace w675311.C
open MvPolynomial w341306 w675311.B w979360 w802443

theorem w598396 : w725441 → v100803 := by
  intro o N n d k R J _ _ _ _ _ _ G x y D ⟨hG, w942729, e, γ, can⟩ ⟨ge, top⟩ fr
  have pt := on hG ge
  have z : ∀ j, aeval x (G j) = 0 := fun j => pt.2 _ (Ideal.subset_span ⟨j, rfl⟩)
  obtain ⟨ρ, Δ, h⟩ := v044035 pt.1 top fr.dual (M := fun j i => aeval x (pderiv i (G j))) (fun j => by
    have := congrArg (aeval x) (hG j).sum_X_mul_pderiv
    rw [map_nsmul, z, smul_zero, map_sum] at this
    exact (Finset.sum_congr rfl fun i _ => by rw [map_mul, aeval_X, mul_comm]).trans this) fun j a => (v113546 (D a) x (G j)).symm.trans (by rw [z, map_zero])
  have w544947 : ∀ ι κ, aeval x (v015178 G ι κ) = ρ ι * Δ κ := fun ι κ => (AlgHom.map_det _ _).trans ((h κ).1 ι)
  have ch : ∀ (O : ValuationSubring R) l, Over k O → x l ≠ 0 → (∀ j, x j / x l ∈ O) → ∃ (S : Fin n → Fin N) (ι₀ : _) (κ : Fin (N - (n + 1)) → Fin N),
      (∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S) ∧ O.valuation (aeval ((x l)⁻¹ • x) (v015178 G ι₀ κ)) = 1 ∧ ∀ ι, O.valuation (aeval ((x l)⁻¹ • x) (v015178 G ι κ)) ≤ 1 ∧
        O.valuation (aeval ((x l)⁻¹ • x) (v015178 G ι κ)) = O.valuation (ρ ι * x l ^ (n + 1) / x l ^ ((N - (n + 1)) * (d - 1))) *
          O.valuation (w740347.w196953.J.w707046 D fun b => x (S b) / x l) := fun O l w628036 w702372 m => by
    have ev : ∀ p : v288669 N k, ((eval₂ ((algebraMap k R).codRestrict O w628036) (fun j => ⟨_, m j⟩) p : O) : R) = aeval ((x l)⁻¹ • x) p := fun p =>
      (eval₂_comp_left O.subtype _ _ p).trans (congrArg (eval₂ (algebraMap k R) · p) (_root_.funext fun j => div_eq_inv_mul _ _))
    obtain ⟨S, ι₀, κ, -, u, c⟩ := o.w747954 N n 0 0 e d k O J ((algebraMap k R).codRestrict O w628036) G γ l (fun j => ⟨_, m j⟩) hG can (Subtype.ext (div_self w702372))
      fun j => Subtype.ext ((ev _).trans ((w479638 (hG j) _ x).trans (by rw [z, mul_zero]; rfl)))
    refine ⟨S, ι₀, κ, c, by rw [← ev]; exact (O.valuation_eq_one_iff _).1 u, fun ι => ⟨by rw [← ev]; exact O.valuation_le_one _, ?_⟩⟩
    obtain ⟨s, t⟩ := (h κ).2 l S w702372 c
    have a : aeval ((x l)⁻¹ • x) (v015178 G ι κ) = (x l)⁻¹ ^ ((N - (n + 1)) * (d - 1)) * aeval x (v015178 G ι κ) := w674735 (fun i j => (hG (ι i)).pderiv) _ x
    have b : O.valuation (Δ κ) = O.valuation (x l ^ (n + 1) * w740347.w196953.J.w707046 D fun b => x (S b) / x l) := by
      rw [w740347.w196953.J.w707046, t]
      rcases Int.units_eq_one_or s with rfl | rfl <;> simp
    rw [a, w544947, map_mul, map_mul, b, ← map_mul, ← map_mul, ← map_mul]
    exact congrArg _ (by rw [inv_pow]; ring)
  refine ⟨ρ, fun ι ι' κ => by rw [w544947, w544947, mul_left_comm], ?_, fun m g => ⟨fun hg O l ι w628036 w702372 w097175 => ?_, fun hg O ⟨_, w628036⟩ => ?_⟩⟩
  · obtain ⟨ι, κ, p, -, q⟩ := w942729 R (algebraMap k R) x pt
    exact ⟨ι, fun r => q (by rw [← aeval_def, map_mul, w544947, r, zero_mul, mul_zero])⟩
  · obtain ⟨S, ι₀, κ, c, u, v⟩ := ch O l w628036 w702372 w097175
    have w605472 : w803620.w387038 (Sum.elim Empty.elim fun u : Unit × Fin n => y u.2) (D ∘ v874003 n) := by
      have := w357546 (v874003 n) fr
      rwa [show y ∘ v874003 n = Sum.elim Empty.elim fun u : Unit × Fin n => y u.2 from _root_.funext (by rintro (⟨⟨⟩⟩ | _); rfl)] at this
    have q := o.w906183 N n d 0 m k k R J Empty Unit (algebraMap k R) G Empty.elim _ Fin.elim0 (fun _ => x) (D ∘ v874003 n) g hG (fun _ => pt)
      (fun c => Subalgebra.algebraMap_mem _ c) (fun i => i.elim0) (top_le_iff.1 (top.ge.trans (IntermediateField.adjoin.mono _ _ _ fun w a => .inr ⟨(), a⟩))) w605472
      (w113447 (v874003 n) hg) O w628036 (fun i => i.elim0) (fun _ => l) (fun _ => S) (fun _ => ι₀) (fun _ => κ) fun _ => ⟨c, w702372, w097175, u⟩
    have q' : O.valuation g ≤ O.valuation (w740347.w196953.J.w707046 D fun b => x (S b) / x l) ^ m :=
      q.trans_eq (congrArg (O.valuation · ^ m) (Matrix.det_submatrix_equiv_self (Equiv.punitProd (Fin n)) (Matrix.of fun a b => D a (x (S b) / x l))))
    rw [← O.valuation_le_one_iff, map_mul, map_pow]
    exact (mul_le_mul' q' le_rfl).trans (by rw [← mul_pow, mul_comm, ← (v ι).2]; exact pow_le_one' (v ι).1 m)
  · obtain ⟨l, w702372, w097175⟩ := w641148 O pt.1
    obtain ⟨S, ι₀, κ, c, u, v⟩ := ch O l w628036 w702372 w097175
    have q := (O.valuation_le_one_iff _).2 (hg O l ι₀ w628036 w702372 w097175)
    refine ⟨fun b => x (S b) / x l, fun b => w097175 _, le_trans (le_of_eq ?_) (mul_le_mul' q le_rfl)⟩
    rw [map_mul, map_pow, mul_assoc, ← mul_pow, ← (v ι₀).2, u, one_pow, mul_one]

end w675311.C
