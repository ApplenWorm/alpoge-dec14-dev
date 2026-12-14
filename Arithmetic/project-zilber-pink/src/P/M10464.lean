import P.M81357
import P.M86607
import P.M71022
import P.M45303
import P.M64522
import P.M89441
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.B
open Matrix w063846 K Polynomial IsLocalRing
open L (w954675)
open Lie (v298013)
open w692049 (w277309 w555103)
open w933418 (w940399 v159054 v083616)
open E (v734540)
variable {p n l : ℕ} [Fact p.Prime]
theorem w992559 {a : ℂ} (h : IsAlgebraic ℚ a) : w399838.Y.w213904 (w399838.Y.w943200 a) (w399838.Y.v836415 1) w399838.Y.w943200 fun (c : ℕ) => ∀ (p : ℕ) [Fact p.Prime] (e : Loc p) (ι : ℚ_[p] →+* ℂ), c < p →
    (∀ x, e.v.ν (ι x) = ‖x‖) → e.v.σ a = a → ∃ x, ι x = a ∧ a ∈ e.w.V :=
  w399838.w814828.v132842 9 (w005984 h) fun R => w399838.w814828.v129527.w213121 R a
variable {H : w555103 n l}
variable {D : w063846}
theorem w064689 (rel : w476069.w537828) (aut : w476069.w271660) (w451289 : w476069.w318497) (w110666 : E.w416950) (w763651 : w937554) : w061877 := fun D C g s => by
  have w597550 := (w763651 D _ s g.w641148).1
  obtain ⟨σ, u₀, al, e₀, w032096⟩ := g.w763651
  obtain ⟨c₁, -, rel⟩ := rel _ _ _ σ
  obtain ⟨c₂, -, aut⟩ := aut _ _ _ σ
  obtain ⟨c₃, -, w451289⟩ := w451289 _ _ _ σ
  obtain ⟨𝒟, -, aut⟩ := aut ⊤
  obtain ⟨Q₀, i₀, w741901⟩ : ∃ Q₀, g.P₀ * Q₀ = 1 ∧ ∀ i j, IsAlgebraic ℚ (Q₀ i j) := by
    obtain ⟨P, e⟩ : ∃ P : w427199 D.n (algebraicClosure ℚ ℂ), (algebraMap _ ℂ).mapMatrix P = g.P₀ :=
      ⟨fun i j => ⟨_, mem_algebraicClosure_iff.2 (al i j)⟩, rfl⟩
    rw [← e, isUnit_iff_isUnit_det, ← RingHom.map_det, isUnit_map_iff] at u₀
    exact ⟨(algebraMap _ ℂ).mapMatrix P⁻¹, by rw [← e, ← map_mul, mul_nonsing_inv _ u₀, map_one],
      fun i j => mem_algebraicClosure_iff.1 (P⁻¹ i j).2⟩
  have bQ := w399838.w814828.w774379 i₀
  choose c w602661 hc using fun x : Fin D.n × Fin D.n => (w992559 (al x.1 x.2)).ex
  choose c' w602661 hc' using fun x : Fin D.n × Fin D.n => (w992559 (w741901 x.1 x.2)).ex
  refine ⟨c₁ + c₂ + c₃ + Finset.univ.sup c + Finset.univ.sup c' + 3, by positivity, fun p _ e eg l d α h => ?_⟩
  subst eg
  have h3 : 3 < p := by omega
  obtain ⟨ι, hι⟩ := v759745 e.toLoc
  have w733864 : e.v.σ.mapMatrix Q₀ = Q₀ := right_inv_eq_right_inv (by
    rw [← show e.v.σ.mapMatrix _ = e.tow837581.P₀ from Matrix.ext e.fix.2.2, ← map_mul]
    exact (congrArg _ i₀).trans (map_one _)) i₀
  choose P w047994 w260135 using fun i j => hc (i, j) p e.toLoc ι ((Finset.le_sup (Finset.mem_univ _)).trans_lt (by omega)) hι (e.fix.2.2 i j)
  choose Q w413276 w565278 using fun i j => hc' (i, j) p e.toLoc ι ((Finset.le_sup (Finset.mem_univ _)).trans_lt (by omega)) hι (congrFun₂ w733864 i j)
  obtain ⟨P, w047994⟩ : ∃ P, ι.mapMatrix P = e.tow837581.P₀ := ⟨P, Matrix.ext w047994⟩
  obtain ⟨Q, rfl⟩ : ∃ Q, ι.mapMatrix Q = Q₀ := ⟨Q, Matrix.ext w413276⟩
  rw [← w047994] at e₀ w032096 i₀ w260135
  have w842588 : Function.Injective (ι.mapMatrix (m := Fin D.n)) := Matrix.map_injective ι.injective
  have i₁ : P * Q = 1 := w842588 (by rw [map_mul, i₀, map_one])
  have e₁ : ∀ x, P * ad e.tow837581.H₀.L _ x = ad D.L _ (P *ᵥ x) * P := fun x => w842588 (by
    rw [map_mul, map_mul, ι.mapMatrix_apply (ad _ _ _), ι.mapMatrix_apply (ad _ _ _), w600122, w600122, e₀]
    exact congrArg (ad D.L ℂ · * _) (funext (ι.map_mulVec P x)).symm)
  let φ := (Rat.castHom ℚ_[p]).mapMatrix (m := Fin D.n)
  have w499812 : ∀ β, ι.mapMatrix (φ β) = v083616 β := fun β => Matrix.ext fun _ _ => map_ratCast ι _
  have ok : ∀ c, c < p → w476069.v364617 c (e.w.V.comap ι).toSubring := fun c l => ⟨_, (e.w285451 _).2 ((hι _).trans_le (by
    rw [norm_inv, Padic.norm_natCast_eq_one_iff.2 (v387606.coprime_iff_not_dvd.2 (mt v387606.dvd_factorial.1 l.not_ge)), inv_one])),
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩
  have w594483 : ∀ c, c < p → w476069.v364617 c (⊤ : Subring ℚ_[p]) := fun c l => (ok c l).imp fun _ h => ⟨trivial, h.2⟩
  obtain ⟨r1, r2, -⟩ := rel ⊤ _ _ (w594483 c₁ (by omega))
  obtain ⟨-, w080042, -⟩ := rel ⊤ _ _ (ok c₁ (by omega))
  obtain ⟨δ, -, k, w456038, w475049⟩ := ((aut _ (w594483 c₂ (by omega)) (Q * φ α * P)).1 ⟨((IsUnit.of_mul_eq_one_right _ i₁).mul
    ((IsUnit.of_mul_eq_one _ (w518282 h)).map φ)).mul (.of_mul_eq_one _ i₁), w790656 i₁ e₁ (w883293 _ h.2.1.1)⟩).exists
  obtain ⟨k', w303567, w824431⟩ := (r2 k (r1 ▸ w456038)).2.2
  obtain ⟨u, u1, t, t1, k₀, w353047, rfl⟩ := (w451289 ⊤ _ _ (ok c₃ (by omega)) k' w303567).2
  obtain ⟨k₁, w629055, w839076⟩ := (w080042 k₀ w353047).2.2
  obtain ⟨b, w747348, w583709⟩ := ok c₂ (by omega)
  have m₁ : ι.mapMatrix (Q * φ α * P * (u * t)) ∈ e.w.V.toSubring.matrix := by
    rw [← one_smul ℚ_[p] (Q * φ α * P), ← w583709, mul_smul, w475049, ← smul_mul_assoc, mul_assoc, ← mul_one (u * t), ← w839076, ← mul_assoc (u * t),
      ← mul_assoc k, w824431, one_mul, map_mul]
    exact mul_mem (fun i j => (e.w.V.comap ι).toSubring.mul_mem w747348 (intCast_mem _ _)) (w080042 k₁ w629055).2.1
  obtain ⟨v, v1, v2⟩ := w214139 i₁ e₁ (w807094 σ _ u1)
  obtain ⟨ν, τ, rfl, t2⟩ := w300525 t1
  obtain ⟨β, w704652, w, dg, w113818⟩ := w997127 e σ i₀ e₀ w032096 ν
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 v387606.ne_zero
  have w416359 : ∀ i, ι (τ i) ≠ 0 := fun i => (_root_.map_ne_zero ι).2 (norm_ne_zero_iff.1 ((t2 i).trans_ne
    (zpow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.2 v387606.ne_zero)))))
  have m₂ : (diagonal fun i => w i / ι (τ i)) ∈ e.w.V.toSubring.matrix := w227797 fun i => by
    rw [← div_mul_div_cancel₀ (zpow_ne_zero (e.tow837581.H₀.wt i ⬝ᵥ ν) p0)]
    refine mul_mem (w113818 i) ((e.w285451 _).2 ?_)
    rw [map_div₀, map_zpow₀, hι, t2, e.v.hp.2]
    exact div_self_le_one _
  have w645496 : ι.mapMatrix P ∈ e.w.V.toSubring.matrix := w260135
  have w904834 : ι.mapMatrix Q ∈ e.w.V.toSubring.matrix := w565278
  have m₃ := mul_mem (mul_mem (mul_mem w645496 m₁) m₂) w904834
  rw [map_mul, map_mul, map_mul, map_mul, v784864 (V := ι.mapMatrix v) (B := ι.mapMatrix (φ β)) i₀ (by rw [← map_mul, v2, map_mul]) (by
    rw [w499812, dg, ι.mapMatrix_apply (diagonal τ), diagonal_map (map_zero ι), diagonal_mul_diagonal]
    exact congrArg (fun d => _ * diagonal d) (funext fun i => (mul_div_cancel₀ (w i) (w416359 i)).symm)), ← map_mul, ← map_mul] at m₃
  obtain ⟨γ, w838305, x1⟩ := w370348 w110666 w597550 h3 v1 (φ α) (φ β) fun i j => (hι _).symm.trans_le ((e.w285451 _).1 (m₃ i j))
  obtain ⟨⟨j, w223984⟩, y2⟩ := mul_mem w838305 w704652
  obtain ⟨d', w617143, w020316⟩ := w025871 (p := p) (w138600 h w223984) fun i j => by
    have : ‖(φ α * φ γ * φ β) i j‖ ≤ 1 := x1 i j
    rw [← map_mul, ← map_mul, mul_assoc] at this
    exact this
  exact ⟨d', _, j, _, w617143, w020316, w991288 w223984, w557443 three_pos (by rw [← w803080 w223984, w410623]; exact (w520097 h3 y2).2.1),
    by rw [mul_assoc, w518282 w223984, mul_one]⟩
end w581521.w380013.B
