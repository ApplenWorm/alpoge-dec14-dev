module
public import P.M36971
public import P.M40247
public import P.M68185
public import P.M56608
public import P.M87933

@[expose] public section

noncomputable section

open w439130.V.w618655 Polynomial
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {ν : v100803 R} {π : R →+* A} {ρ : R →+* B}
  {G : ℕ → ℕ} (hG : w767388 G) {i b : ℕ} {s : w119141} {ψ φ : Type}
include hG

theorem w405588.w594444 (h : w405588 ν (G^[i + 80] b) π ρ) (hs : s.w841495 (G^[i] b)) {c : w972627 s φ}
    (hc : c.w841495 (G^[i] b)) {t : w189896 s φ R} (ht : t.w841495 ν (G^[i] b))
    (H : (t.w560990 ρ).w776169 c) : (t.w560990 π).w776169 c := by
  have key : ∀ x y : R, ν.size x ≤ G^[i + 79] b → ν.size y ≤ G^[i + 79] b → ρ x = ρ y → π x = π y :=
    fun x y hx hy hxy => h.eq hG hx hy hxy
  have hε : ∀ f, 8 * c.ε f ≤ G^[i + 2] b := fun f => hG.v764192 (by have := c.w421817 f; omega)
  have hq : ∀ f, ν.size (t.base.w389306 ^ (8 * c.ε f)) ≤ G^[i + 3] b := fun f =>
    ν.v049081 hG (hG.up ht.base.w389306 (by omega)) (hε f)
  refine ⟨(h.v105279 hG (i := i + 60) (by omega)).w561930 hG hs ht.base H.base,
    h.w505140 hG hs ht.base ht.classes H.classes, fun f => ?_, fun f a => ?_, fun f k hk hk' => ?_,
    fun f a => ?_⟩
  · show π _ = 1
    rw [← map_one π]
    exact key _ _ (hG.up (ht.classes.scale f _) (by omega)) (ν.v207317 hG) (by rw [map_one]; exact H.w475453 f)
  · show π _ * π _ = π _ ^ _
    rw [← map_mul, ← map_pow]
    refine key _ _ (hG.up (ν.v904578 hG (ht.quotient f a) (ht.classes.scale f _)) (by omega))
      (hG.up (hq f) (by omega)) ?_
    rw [map_mul, map_pow]
    exact H.w336860 f a
  · show π _ = π _ ^ _
    rw [← map_pow]
    have hA : c.A * c.ε f ≤ G^[i] b :=
      (Nat.mul_le_mul_left c.A (c.w421817 f)).trans (by rw [mul_one]; exact hc.w049599)
    refine key _ _ (hG.up (ht.classes.scale f _) (by omega))
      (hG.up (ν.v049081 hG ht.base.w389306 hA) (by omega)) ?_
    rw [map_pow]
    exact H.w505449 f k hk hk'
  · have hcard : (Finset.univ : Finset (Fin (w406514 s.σ.g 4))).card ≤ G^[i + 6] b := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact w953198 hG (i := i + 2) (hG.up hs.model.w236986 (by omega)) (hG.v764192 (by norm_num))
    have hx : ν.size (∑ l, t.M f l * ((t.classes.table f (c.line f l)).τ (c.w818079 f l a)).coeff (c.index f l)) ≤
        G^[i + 7] b :=
      ν.v812981 hG hcard fun l _ => hG.up (ν.v904578 hG (hG.up (ht.matrix f l) (by omega))
        (ν.w940624 hG ((ht.classes.table f _).trace _) _)) (by omega)
    have hy : ν.size (if a = c.pivot then t.base.U * t.base.q ^ (8 * c.ε f) * t.classes.scale f (s.w158312 a)
        else 0) ≤ G^[i + 5] b :=
      ν.w634057 hG (ν.v904578 hG (ν.v904578 hG (hG.up ht.base.U (by omega))
        (ν.v049081 hG (hG.up ht.base.q (by omega)) (hε f))) (hG.up (ht.classes.scale f _) (by omega)))
        (ν.v827238 hG)
    have hxy := key _ _ (hG.up hx (by omega)) (hG.up hy (by omega)) (by
      have := H.dual f a
      simp only [w189896.w560990, w950109.w560990, w201712.w560990, w130153.w560990, coeff_map] at this
      simp only [map_sum, map_mul, map_pow, apply_ite ρ, map_zero]
      exact this)
    simp only [map_sum, map_mul, map_pow, apply_ite π, map_zero] at hxy
    simp only [w189896.w560990, w950109.w560990, w201712.w560990, w130153.w560990, coeff_map]
    exact hxy

theorem w405588.w226003 (h : w405588 ν (G^[i + 80] b) π ρ) (hs : s.w841495 (G^[i] b)) {c : w695717 s ψ φ}
    (hc : c.w841495 (G^[i] b)) {t : w577912 s ψ φ R} (ht : t.w841495 ν (G^[i] b))
    (H : (t.w560990 ρ).w776169 c) : (t.w560990 π).w776169 c := by
  have key : ∀ x y : R, ν.size x ≤ G^[i + 79] b → ν.size y ≤ G^[i + 79] b → ρ x = ρ y → π x = π y :=
    fun x y hx hy hxy => h.eq hG hx hy hxy
  have w387345 : ∀ f, ν.size (t.small c f) ≤ G^[i] b := fun f => ht.w608361 hG c f
  have w107972 : ∀ k, ν.size (t.base.v080867 k) ≤ G^[i] b := fun k => ht.base.branch _
  refine ⟨(h.v105279 hG (i := i + 60) (by omega)).w561930 hG hs ht.base H.base,
    h.w505140 hG hs ht.base ht.classes H.classes,
    fun f => (h.v105279 hG (i := i + 60) (by omega)).w561992 hG hs ht.base (ht.pair f) hc.power (H.pair f),
    fun f => ?_, fun f k hk => ?_, fun f j k hjk => ?_, fun f j k hjk => ?_⟩
  · show π _ = π _ ^ _
    rw [← map_pow]
    have hE : 8 * (8 * s.σ.g - 8) * c.ε f ≤ G^[i + 4] b :=
      (Nat.mul_le_mul_left _ (c.w421817 f)).trans (by
        rw [mul_one]
        exact hG.v904578 (hG.v764192 (i := i + 1) (by norm_num)) (w462098 hG hs.model.w236986))
    refine key _ _ (hG.up (ht.classes.scale f _) (by omega))
      (hG.up (ν.v049081 hG (hG.up ht.base.q (by omega)) hE) (by omega)) ?_
    rw [map_pow]
    exact H.w191871 f
  · show π _ = π _ ^ _
    rw [← map_pow]
    have hA : c.A * c.ε f ≤ G^[i] b :=
      (Nat.mul_le_mul_left c.A (c.w421817 f)).trans (by rw [mul_one]; exact hc.w049599)
    refine key _ _ (hG.up (ht.classes.scale f _) (by omega))
      (hG.up (ν.v049081 hG ht.base.w389306 hA) (by omega)) ?_
    rw [map_pow]
    exact H.w505449 f k hk
  · have := H.part f j k hjk
    rw [w577912.w590580, show (t.w560990 ρ).base = t.base.w560990 ρ from rfl, w201712.w985313,
      w201712.w985313] at this
    rw [w577912.w590580, show (t.w560990 π).base = t.base.w560990 π from rfl, w201712.w985313,
      w201712.w985313]
    change (π _ - π _) * π _ ^ _ = π _ ^ _ * π _
    change (ρ _ - ρ _) * ρ _ ^ _ = ρ _ ^ _ * ρ _ at this
    rw [← map_sub, ← map_pow, ← map_pow, ← map_mul, ← map_mul]
    rw [← map_sub, ← map_pow, ← map_pow, ← map_mul, ← map_mul] at this
    exact key _ _ (hG.up (ν.v904578 hG (ν.v796781 hG (w107972 k) (w107972 j)) (ν.v049081 hG (hG.up (w387345 f) (by omega))
        (hG.up (hc.raise f j k) (by omega)))) (by omega))
      (hG.up (ν.v904578 hG (ν.v049081 hG (w387345 f) (hc.lower f j k)) (hG.up (ht.part f j k) (by omega))) (by omega)) this
  · have := H.w633405 f j k hjk
    rw [w577912.w590580] at this
    rw [w577912.w590580]
    change π _ * π _ = _
    change ρ _ * ρ _ = _ at this
    rw [← map_mul]
    rw [← map_mul] at this
    exact key _ _ (hG.up (ν.v904578 hG (ht.part f j k) (ht.w633405 f j k)) (by omega)) (hG.up (w387345 f) (by omega)) this

end w439130.w250134
