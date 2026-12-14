import P.M33789

set_option autoImplicit false
noncomputable section
namespace w581521.w240050.w837581
open Matrix Complex Filter Topology w581521.w240050.Ab
open w964983 (v930430)
open w964983.P (w893910)
open v783488.w851393 (w206181)
variable {D : w063846} (K : w151962 D) (H : w947202) {k w r : ℕ} {x y : w295602 D.n ℝ} {T : w773707 D} {β : w473129 D.n} {e : w427199 D.n ℝ}
  {θ η : w295602 D.n ℝ → Fin r → ℂ} {h h' : w427199 D.n ℂ}

def Q (k : ℕ) (e : w427199 D.n ℝ) (η θ : w295602 D.n ℝ → Fin r → ℂ) (h : w427199 D.n ℂ) (x : w295602 D.n ℝ) : Prop :=
  ∃ T : w773707 D, T.σ = .refl ℂ ∧ T.y = x ∧ K.w031389 T k η θ ∧ T.h * e.map ofReal = h * e.map ofReal

include H K in
theorem w235642 (cm : w294633) (w140793 : w705121 D e) (s : T.σ = .refl ℂ) {Γ : Subgroup (w473129 D.n)} (i : Γ.relIndex (D.w499190 3) ≠ 0)
    (p : ∀ γ ∈ Γ, γ ∈ D.w499190 3 → ∃ β ∈ D.w499190 3, T.h * v930430 D γ * e.map ofReal = v930430 D β * T.h * e.map ofReal) :
    ∃ a, w872068 D a ∧ v083616 D a * e.map ofReal = T.h * e.map ofReal ∧ w343542 a *ᵥ T.y = T.y' := by
  obtain ⟨c, a1, a2, a3, w560602, -⟩ := (H.w648164 D K T).2.2.2.2.2.2.1
  rw [s] at a1 w560602
  replace w560602 : c.h = T.h⁻¹ := w560602
  have u := T.ok.2.2.1.1
  have z : ∀ γ ∈ D.w499190 3, v930430 D γ * e.map ofReal = e.map ofReal * v930430 D γ := fun γ m => w510114 γ ▸ w745872 K H T w140793 (w965241 H m)
  obtain ⟨a, q, p1, p2⟩ := cm D e c Γ w140793 a1 (v276023 H w140793 a1) i fun γ m => (p γ m.1 m.2).imp fun β b => ⟨b.1, calc
    _ = T.h⁻¹ * (T.h * v930430 D γ * e.map ofReal) * T.h⁻¹ := by rw [w560602, mul_assoc T.h, nonsing_inv_mul_cancel_left _ _ u, z γ m.2]
    _ = _ := by rw [b.2, mul_assoc (v930430 D β), v276023 H w140793 s, ← mul_assoc (v930430 D β), mul_assoc T.h⁻¹,
      mul_nonsing_inv_cancel_right _ _ u, z β b.1, ← mul_assoc, ← w560602, v276023 H w140793 a1]⟩
  have q' := ((H.el D).2.1 a q).1
  have w674330 := w240050.K.w903344 q.1
  replace p1 : e.map ofReal * v083616 D a = _ := (Matrix.map_mul (f := ofRealHom)).symm.trans p1
  refine ⟨_, q', ?_, by rw [← a3, ← p2, mulVec_mulVec, mul_eq_one_comm.1 w674330, one_mulVec, a2]⟩
  have w399631 : v083616 D a * v083616 D a⁻¹ = 1 := (Matrix.map_mul (f := ofRealHom)).symm.trans
    ((congrArg (·.map ofReal) w674330).trans (Matrix.map_one _ ofReal_zero ofReal_one))
  rw [← mul_one (T.h * _), ← w399631, ← mul_assoc, mul_assoc T.h, p1, w560602, ← mul_assoc, v276023 H w140793 s, mul_nonsing_inv_cancel_right _ _ u,
    w745872 K H T w140793 q']

variable {K} (B : w053045 3 k θ)
include H B
theorem w946033 (s : T.σ = .refl ℂ) (j : K.w031389 T k η θ) : ∀ᶠ x in 𝓝[D.X] T.y, Q K k e η θ T.h x := by
  obtain ⟨t, p⟩ := (H.w648164 D K T).2.2.2.2.2.2.2.2.1 s
  filter_upwards [(tendsto_const_nhds.prodMk tendsto_id).eventually ((H.w040329 D K _ T.ok.2.2.1 _ T.ok.1 _ t).2.1 _
    self_mem_nhdsWithin), eventually_all.2 fun i => eventually_eventually_nhdsWithin.2 ((p _ _ _).1 (j i)).2,
    self_mem_nhdsWithin] with x a b hx
  obtain ⟨d, d1, d2, -, w485701, -, w644158⟩ := mk K H T T.ok.2.2.1 hx (a T.ok.2.2.1).1 (H.w648164 D K T).1
  exact ⟨d, d1, d2, fun i => w644158 _ _ _ (w499379 H (B.2.2.1 i).1 (a T.ok.2.2.1).2) (b i), by rw [w485701]⟩
theorem shift (w140793 : w705121 D e) (a : Q K k e η θ h x) (b : Q K k e η θ h' x) (p : Q K k e η θ h y) : Q K k e η θ h' y := by
  obtain ⟨c, c1, c2, w915672, w905775⟩ := a
  obtain ⟨d, d1, d2, d3, w485701⟩ := b
  obtain ⟨T, t1, t2, w823203, w748634⟩ := p
  obtain ⟨β, m, -, q, -⟩ := w312434 H B w140793 w915672 (d1.trans c1.symm) (d2.trans c2.symm) d3
  obtain ⟨u, u1, w780697, -, u4, w801816⟩ := post K H T (w965241 H m)
  exact ⟨u, u1.trans t1, w780697.trans t2, fun i => (w801816 _ _ _ (B.2.2.1 i).1).2 (w317114 H (w823203 i) (fun _ _ => rfl) fun x hx => by
    rw [w536385, w666471 H.cn (B.2.2.1 i) m hx]), by rw [u4, w510114, mul_assoc, w748634, ← w485701, q c1, mul_assoc, w905775]⟩
theorem const (w140793 : w705121 D e) (a : ∀ x ∈ D.X, ∃ T : w773707 D, T.σ = .refl ℂ ∧ T.y = x ∧ K.w031389 T k η θ) (hx : x ∈ D.X) (hy : y ∈ D.X) :
    Q K k e η θ h x → Q K k e η θ h y :=
  isPreconnected_connectedComponentIn.induction₂' (fun x y => Q K k e η θ h x → Q K k e η θ h y) (fun x hx => by
    obtain ⟨T, t1, rfl, w823203⟩ := a x hx
    exact (w946033 H B t1 w823203).mono fun y p => ⟨fun q => shift H B w140793 ⟨T, t1, rfl, w823203, rfl⟩ q p,
      fun q => shift H B w140793 p q ⟨T, t1, rfl, w823203, rfl⟩⟩) (fun _ _ _ _ _ _ p q => q ∘ p) hx hy

omit B in
theorem w183893 (la : w111948) (cm : w294633) : w646023 := by
  intro D K k r θ B e c w140793 he w707046 t
  refine ⟨fun j f m => ⟨?_, ?_⟩, fun g d q s p w083718 => ?_⟩
  · exact (up H B w707046 (fun x hx => (t x hx).2) (ι := Unit) (fun _ => dvd_mul_right k j) fun _ => m).elim fun f h => ⟨_, h.1 ()⟩
  · exact (v105279 H B w707046 t (ι := Unit) (fun _ => dvd_mul_right k j) fun _ => m).elim fun f h => ⟨_, h.1 ()⟩
  obtain ⟨η, e1, e2⟩ := up H B w707046 (fun x hx => (t x hx).2) (fun _ => dvd_rfl) fun i => w194604 (K := K) H B dvd_rfl (w091033 H B i) q
  obtain ⟨T, t1, t2, w823203, w748634, w874698, w673434⟩ := w903317 K H q s p
  have w289926 : K.w031389 T k (fun y i => η i y) θ := fun i => (w673434 _ _ _ _ (w083718 i)).2 (e1 i).2
  obtain ⟨Γ, i, hΓ⟩ := w006465 H fun i => (e1 i).1
  obtain ⟨a, w342685, a1, a2⟩ := w235642 K H cm w140793 t1 i fun γ m w894543 => by
    obtain ⟨v, v1, v2, v3, w490815⟩ := const H B w140793 (fun x hx => by
      obtain ⟨c', ⟨c1, c2, -⟩, w905775⟩ := e2 x hx
      obtain ⟨d', d1, d2, d3⟩ := (t _ ((w425014 H q).2 _ c'.ok.1)).1
      obtain ⟨T, t1, t2, -, -, -, w673434⟩ := w903317 K H q (d1.trans c1.symm) d2
      exact ⟨T, t1, t2.trans c2, fun i => (w673434 _ _ _ _ (d3 i)).2 (w905775 i)⟩) T.ok.1 ((w425014 H (w965241 H w894543)).2 _ T.ok.1) ⟨T, t1, rfl, w289926, rfl⟩
    obtain ⟨u, u1, w780697, -, u4, -, w287050⟩ := pre K H (w965241 H w894543) T.ok.1 v2
    obtain ⟨β, w747348, -, w583709, -⟩ := w312434 H B w140793 w289926 (u1.trans (v1.trans t1.symm)) w780697 fun i =>
      w317114 H (w287050 _ _ _ (v3 i)) (fun x hx => by rw [w536385]; exact hΓ γ m i x hx) fun _ _ => rfl
    exact ⟨β, w747348, by rw [← w583709 t1, u4, ← w510114, mul_assoc, mul_assoc, w745872 K H T w140793 (w965241 H w894543), ← mul_assoc, ← mul_assoc, w490815]⟩
  have ch := (H.f670928 D e w140793).2.2.1 c he
  have l1 : K.lam T ^ k = 1 := mul_right_cancel₀ (pow_ne_zero k (H.w648164 D K c).1) (by
    rw [← mul_pow, w874698, one_mul]
    exact la D K k r θ B _ θ (fun x hx => (t x hx).2) _ d _ c ⟨s, rfl, w083718⟩ ⟨rfl, rfl, w707046⟩)
  refine ⟨a, w342685, by rw [← t2, a2, w823203], by rw [← w748634, mul_assoc, mul_assoc, ch, ← mul_assoc, ← mul_assoc, a1], fun j f f' J =>
    (w673434 _ _ _ _ J).1 ((((H.w648164 D K T).2.2.2.2.2.2.2.2.1 t1).2 _ _ _).2 ⟨w823203 ▸ (w957165 H J).2.1,
      eventually_mem_nhdsWithin.mono fun x hx => ?_⟩)⟩
  obtain ⟨w617143, w020316⟩ := ((H.f670928 D e w140793).2.2.2 x hx).1 _ _ a1
  rw [pow_mul, l1, one_pow, one_smul, ← w887551 K H w342685 hx, w367446, w367446, w617143, w020316]

omit H B in
theorem w700060 (cn : w964983.w731612) (w040329 : w650551) (w648164 : w410158) (f670928 : w348088) (it : w291498) (rk : w094337) (un : w747509) (w384715 : w705571) (w283160 : w846882) (el : w159209)
    (la : w111948) (cm : w294633) : w646023 := w183893 ⟨cn, w040329, w648164, f670928, it, rk, un, w384715, w283160, el⟩ la cm

end w581521.w240050.w837581
