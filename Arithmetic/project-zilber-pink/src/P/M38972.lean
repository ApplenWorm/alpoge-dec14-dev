import P.M44486
import P.M25579
import P.M95820
set_option autoImplicit false
noncomputable section

namespace w581521.w612598.Q
open Matrix w581521.Z.v080436
open w692049 (w962158 Eqv v080436)
open W (w039537)
open w581521.w234091 (w917721 w125699 w825642 w641549 w014140)
variable {D : w063846} {n p E N q : ℕ} {g : w427199 D.n ℚ} {A S : w427199 n ℚ}

theorem w366866 (h : D.Hom D g) (d : g.det ≠ 0) : D.v463352 D g := w971319 d.isUnit h.1 h.2
theorem w039603 : w962158 q A ↔ 0 < q ∧ A.det ≠ 0 ∧ q • A ∈ w935529 n ∧ q • A⁻¹ ∈ w935529 n := by
  simp only [w962158, Nat.cast_smul_eq_nsmul]
  exact and_congr_right' (and_congr_right' ⟨fun ⟨a, b, x, y⟩ => ⟨⟨a, x⟩, b, y⟩, fun ⟨⟨a, x⟩, b, y⟩ => ⟨a, b, x, y⟩⟩)
theorem w470265 : Eqv p N A 1 ↔ ∃ j : ℕ, ∃ S ∈ w935529 n, p ^ j • (A - 1) = N • S := by
  simp only [Eqv, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  exact exists_congr fun _ => ⟨fun ⟨a, x⟩ => ⟨_, ⟨a, rfl⟩, x⟩, fun ⟨_, ⟨a, e⟩, x⟩ => ⟨a, x.trans (congrArg _ e.symm)⟩⟩
theorem w440266 (h : g ∈ w056596 D p E N) : D.v463352 D g := w366866 h.1 h.2.1.choose_spec.2.2.1
theorem w858857 (γ : w473129 n) : w430843 γ ∈ w935529 n := ⟨γ.1, rfl⟩
theorem w658983 (γ : w473129 n) : w430843 γ * w430843 γ⁻¹ = 1 := (map_mul (w622489 n) _ _).symm.trans ((congrArg _ γ.mul_inv).trans (map_one _))
theorem w073250 (a : A ∈ w935529 n) (s : S ∈ w935529 n) (c : N.Coprime q) (e : q • A = N • S) : ∃ T ∈ w935529 n, A = N • T := by
  obtain ⟨x, y, h⟩ := Nat.isCoprime_iff_coprime.2 c
  refine ⟨_, add_mem (zsmul_mem a x) (zsmul_mem s y), ?_⟩
  rw [smul_add, smul_comm N y, ← e, ← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, mul_comm _ x, h, one_smul]
theorem w261163 {γ δ : w473129 D.n} {M : ℕ} (a : γ ∈ D.w499190 M) (b : δ ∈ D.w499190 M) (c : γ * δ ∈ D.w499190 N) (h : g ∈ w056596 D p E N) :
    w430843 γ * g * w430843 δ ∈ w056596 D p E N := by
  have i := w846888 (w846888 (w287438 a) (w440266 h)) (w287438 b)
  obtain ⟨-, ⟨j, l, d⟩, e⟩ := h
  obtain ⟨q0, -, d1, d2⟩ := w039603.1 d
  obtain ⟨m, S, s, e⟩ := w470265.1 e
  obtain ⟨T, t, c⟩ := w894007 (w751940 c)
  replace c : w430843 γ * w430843 δ = 1 + N • T := (map_mul (w622489 _) _ _).symm.trans c
  refine ⟨i.2.2, ⟨j, l, w039603.2 ⟨q0, (w823828 i).ne_zero, ?_, ?_⟩⟩, w470265.2 ⟨m, _, add_mem
    (mul_mem (mul_mem (w858857 γ) s) (w858857 δ)) (nsmul_mem t (p ^ m)), ?_⟩⟩
  · rw [← smul_mul_assoc, ← mul_smul_comm]
    exact mul_mem (mul_mem (w858857 γ) d1) (w858857 δ)
  · rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv (w658983 γ), inv_eq_right_inv (w658983 δ), ← mul_smul_comm,
      ← smul_mul_assoc]
    exact mul_mem (w858857 _) (mul_mem d2 (w858857 _))
  · rw [smul_add, ← smul_mul_assoc, ← mul_smul_comm, ← e, mul_smul_comm, smul_mul_assoc, smul_comm N, ← smul_add, mul_sub,
      sub_mul, mul_one, c]
    congr 1
    abel

theorem v500975 : w447711 := by
  intro D p E N pp c
  classical
  refine ⟨fun g h γ a => ⟨w261163 a (inv_mem a) (by rw [mul_inv_cancel]; exact one_mem _) h, fun b => ?_⟩, ?_⟩
  · have := w261163 b (one_mem _) (by rwa [mul_one]) h
    rwa [show w430843 (1 : w473129 D.n) = 1 from map_one (w622489 _), mul_one] at this
  rcases eq_or_ne E 0 with rfl | w465394
  · exact ⟨∅, Nat.zero_le _, by simp, fun g ⟨_, ⟨j, l, _⟩, _⟩ => ((pow_pos pp.pos j).not_ge l).elim⟩
  obtain ⟨j, l, d⟩ : ∃ j, p ^ j ≤ E ∧ ∀ g ∈ w056596 D p E N, p ^ j • g ∈ w935529 _ ∧ ∃ B, w622489 _ B = p ^ j • g⁻¹ :=
    ⟨Nat.log p E, Nat.pow_log_le_self p w465394, fun g ⟨_, ⟨j, l, d⟩, _⟩ => by
      obtain ⟨i, e⟩ := Nat.exists_eq_add_of_le' (Nat.le_log_of_pow_le pp.one_lt l)
      rw [e, pow_add, mul_smul, mul_smul]
      exact ⟨nsmul_mem (w039603.1 d).2.2.1 _, nsmul_mem (w039603.1 d).2.2.2 _⟩⟩
  choose! d B hB using d
  have q0 := pow_pos pp.pos j
  haveI : NeZero (p ^ j * p ^ j) := ⟨by positivity⟩
  let κ := fun g => (B g).map (Int.castRingHom (ZMod (p ^ j * p ^ j)))
  refine ⟨(Finset.univ.filter fun b => ∃ g ∈ w056596 D p E N, κ g = b).image (Function.invFunOn κ (w056596 D p E N)),
    Finset.card_image_le.trans ((Finset.card_le_univ _).trans ?_), fun g h => ?_, fun g h => ?_⟩
  · rw [show Fintype.card (w427199 D.n (ZMod (p ^ j * p ^ j))) = ((p ^ j * p ^ j) ^ D.n) ^ D.n by
      simp [Matrix, ZMod.card], ← pow_mul, ← sq, ← sq, ← pow_mul (p ^ j)]
    exact Nat.pow_le_pow_left l _
  · obtain ⟨b, m, rfl⟩ := Finset.mem_image.1 h
    exact Function.invFunOn_mem (Finset.mem_filter.1 m).2
  obtain ⟨h₀, e⟩ := Function.invFunOn_pos (f := κ) ⟨g, h, rfl⟩
  refine Exists.imp (fun γ a => ⟨a.1, _, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, g, h, rfl⟩), a.2⟩)
    (?_ : ∃ γ ∈ D.w499190 N, g = w430843 γ * Function.invFunOn κ (w056596 D p E N) (κ g))
  generalize Function.invFunOn κ (w056596 D p E N) (κ g) = g₀ at h₀ e
  obtain ⟨W, w, e⟩ := w670186.1 (w014140.2 e)
  rw [hB g h, hB g₀ h₀, mul_smul, ← smul_add] at e
  have u := w823828 (w440266 h₀)
  obtain ⟨m, S, s, e1⟩ := w470265.1 h.2.2
  obtain ⟨m₀, S₀, s₀, e2⟩ := w470265.1 h₀.2.2
  obtain ⟨T, t, w694113⟩ := w073250 (A := g * g₀⁻¹ - 1) (q := p ^ m * p ^ m₀ * p ^ j) (by
      rw [w772506 q0 e, mul_add, mul_nonsing_inv _ (w823828 (w440266 h)), add_sub_cancel_left, mul_smul_comm, ← smul_mul_assoc]
      exact mul_mem (d g h) w) (mul_mem (sub_mem (nsmul_mem s (p ^ m₀)) (nsmul_mem s₀ (p ^ m))) ⟨_, hB g₀ h₀⟩)
    (by rw [← pow_add, ← pow_add]; exact c.pow_right _) (by
      rw [← smul_mul_assoc, smul_sub N, smul_comm N, smul_comm N, ← e1, ← e2, smul_comm (p ^ m₀), ← smul_sub, ← smul_sub,
        smul_smul, smul_mul_smul_comm, sub_sub_sub_cancel_right, sub_mul, mul_nonsing_inv _ u])
  obtain ⟨γ, a, b⟩ := w728312 (w846888 (w440266 h) (w886663 (w440266 h₀))) t (eq_add_of_sub_eq' w694113)
  exact ⟨γ, a, by rw [b, nonsing_inv_mul_cancel_right _ _ u]⟩

theorem w485511 {R : Type} [Ring R] {a b u u' s t : R} (h : a = b * u + s) (h' : u * u' = 1 + t) : b = a * u' - s * u' - b * t := by
  rw [h, add_mul, mul_assoc, h']; noncomm_ring

theorem w754151 (pc : w234091.w516496) (hk : w234091.w678707) : w397094 := by
  intro D C σ y u p E N _ ⟨w314287, w447294, _⟩ mk α h
  obtain ⟨u', wf, mk', fl⟩ := (w234091.v674970 D (w234091.w964141 C) σ y y u mk).1
  obtain ⟨x, v, m, c⟩ := ((C.lin N _ _ _ _ w314287 w447294 mk').choose_spec.2 _ (h.1.2 y (C.wf _ _ _ _ mk).1)).1
  obtain ⟨β, i, ⟨d, A, B, d0, hA, hB, w265582⟩, rfl, -⟩ := hk D D _ _ _ α y y x u' v (pc D D C C) (w440266 h) mk' m
  refine ⟨β, ?_, (fl N w314287 _ _).2 ⟨v, m, c⟩⟩
  obtain ⟨v', -, w136914⟩ := C.inv _ _ _ _ m
  obtain ⟨e, B', -, e0, hB', -⟩ := w234091.w106430 β⁻¹ 0
  have M0 : 0 < d * (N * e) := by positivity
  have w269440 : N ∣ d * (N * e) := (dvd_mul_right N e).mul_left d
  obtain ⟨S, s, w456038⟩ := w670186.1 (w265582 _ M0)
  obtain ⟨T, t, w475049⟩ := w894007 (wf.inv _ M0).1
  obtain ⟨T', t', w303567⟩ := w894007 (w641549 (w136914 _ M0))
  obtain ⟨W, w, w824431⟩ := w670186.1 (w917721 (w125699 ((C.wf _ _ _ _ m).2.2.2.1 N _ M0 w269440)) (w917721 c (wf.w555095 N _ M0 w269440).2))
  rw [Nat.cast_smul_eq_nsmul] at hA hB hB'
  rw [map_mul, map_mul, show w622489 _ A = _ from hA, show w622489 _ B = _ from hB, mul_smul_comm, smul_mul_assoc, mul_smul,
    ← smul_add] at w456038
  replace w456038 := w772506 d0 w456038
  rw [map_mul] at w475049 w303567
  have z := fun A : w427199 D.n ℤ => (w622489 D.n).mem_range_self A
  have w747348 : d • β ∈ w935529 _ := ⟨B, hB⟩
  have w583709 : e • β⁻¹ ∈ w935529 _ := ⟨B', hB'⟩
  have w617143 := z (u (d * (N * e)))
  have w020316 := z (u' (d * (N * e)))
  have w209388 := z (v (d * (N * e)))
  have w574720 := z (v' (d * (N * e)))
  generalize w622489 _ (u _) = U at w475049 w617143
  generalize w622489 _ (u' _) = U' at w456038 w475049 w824431 w020316
  generalize w622489 _ (v _) = V at w456038 w303567 w824431 w209388
  generalize w622489 _ (v' _) = V' at w303567 w574720
  obtain ⟨R, r, f1⟩ : ∃ R ∈ w935529 D.n, β = V * α * U - N • R := ⟨_, nsmul_mem (add_mem (mul_mem s w617143) (mul_mem w747348 t)) e,
    (w485511 w456038 w475049).trans (by simp only [smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, sub_sub, mul_comm d, mul_assoc N])⟩
  have w026888 := w823828 (w440266 h)
  obtain ⟨-, ⟨j, l, w807418⟩, ev⟩ := h
  obtain ⟨q0, -, d1, d2⟩ := w039603.1 w807418
  obtain ⟨m, Y, hY, ev⟩ := w470265.1 ev
  refine ⟨i.2.2, ⟨j, l, w039603.2 ⟨q0, (w823828 i).ne_zero, ?_, ?_⟩⟩, w470265.2 ⟨m, _, add_mem (mul_mem (mul_mem w209388 hY) w617143)
    (nsmul_mem (sub_mem (add_mem (nsmul_mem t (d * e)) (mul_mem w w617143)) r) (p ^ m)), ?_⟩⟩
  · rw [f1, smul_sub, ← smul_mul_assoc, ← mul_smul_comm]
    exact sub_mem (mul_mem (mul_mem w209388 d1) w617143) (nsmul_mem (nsmul_mem r _) _)
  · have f2 : (U' + N • (e • β⁻¹ * S)) * α⁻¹ = β⁻¹ * V + 0 := by
      rw [add_zero, ← mul_nonsing_inv_cancel_right _ (β⁻¹ * V) w026888, mul_assoc β⁻¹, w456038, mul_add,
        nonsing_inv_mul_cancel_left _ _ (w823828 i), mul_smul_comm, mul_smul, smul_mul_assoc]
    have w207706 : β⁻¹ * (d * (N * e)) • T' = (d * N) • (e • β⁻¹ * T') := by
      rw [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
    have w816711 := w485511 f2 w303567
    rw [w207706, zero_mul, sub_zero] at w816711
    generalize e • β⁻¹ = Z at w816711 w583709
    rw [w816711, smul_sub, ← smul_mul_assoc, ← mul_smul_comm]
    exact sub_mem (mul_mem (mul_mem (add_mem w020316 (nsmul_mem (mul_mem w583709 s) _)) d2) w574720) (nsmul_mem (nsmul_mem (mul_mem w583709 t') _) _)
  · rw [smul_add N, ← smul_mul_assoc, ← mul_smul_comm, ← ev, mul_smul_comm, smul_mul_assoc, smul_comm N, ← smul_add, f1, mul_sub,
      sub_mul, mul_one, smul_sub N, smul_add N, smul_smul, mul_left_comm N, ← smul_mul_assoc, ← sub_eq_of_eq_add' w824431,
      ← sub_eq_of_eq_add' w475049, sub_mul]
    congr 1
    abel

end w581521.w612598.Q
