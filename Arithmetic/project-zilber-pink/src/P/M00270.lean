import P.M77963
import P.M76120
import P.M95694
import P.M23213
import P.M25579

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace w399838.w276988.w038516
open w581521 w581521.Z w581521.H Matrix K Filter Real
variable {F : ℕ → ℕ} {S : w911996} {D : w063846} {α : w427199 D.n ℚ} {R r b : ℕ} {y : w295602 D.n ℝ}

theorem w726233 (𝒯 : Finset (Finset (Fin r))) {G : (Fin r → ℂ) × (Fin r → ℂ) → Prop} (B : w524132 R) (l : r ≤ R) (h : w671894 R G) :
    (w580425 (A 60 R) fun p : ℝ × ℝ => ∀ u, G u → w675108 𝒯 p.1 u.2 → w675108 𝒯 p.2 u.1) ∧ w580425 (A 60 R) fun t : ℝ => ∀ u, G u → w675108 𝒯 t u.2 := by
  have := v783589.w175094.w975141 B
  have : w219439 (w975141 B) r 0 := ⟨l⟩
  have := (w673381.v376620 (s := w975141 B) h).v054026.comp
  exact ⟨w946645 (w975141 B) 60, w402775 (w975141 B) 60⟩
theorem v182749 (h : D.v463352 D α) : w271790 D D α 0 := by
  refine ⟨h.2.2.1, ⟨by simp [ad], Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_⟩, fun y m => (add_zero (w343542 α *ᵥ y)).symm ▸ h.2.2.2 y m⟩
  have b : D.Sub ⊥ := fun _ _ b hb => by rw [(Submodule.mem_bot ℚ).1 hb, mulVec_zero]; exact zero_mem _
  rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨b, zero_mem _⟩ : D.v804134 0 ≤ ⊥) u), mulVec_zero]
theorem v556037 : w343542 (0 : w427199 D.n ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
theorem w043570 (B : w524132 R) : v080436 3 R := ⟨by decide, dvd_rfl, le_trans (by decide) B⟩
theorem w063210 {K : ℝ} (o : 0 ≤ K) (h : ∀ i j, |(α i j : ℝ)| ≤ K) : ‖v481252 D α y‖ ≤ D.n * (K * ‖y‖) :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 (w384949.w949409 (M := α.map Rat.cast) h y)
variable (C : D.v410370)
theorem v381367 : D.Base 3 (C.θ 3) (C.𝒯 3) := (C.base 3 (by decide) dvd_rfl).1
theorem v585129 (h : y ∈ D.X) : 0 < v994369 (C.𝒯 3) (C.θ 3 y) := by
  obtain ⟨T, m, n⟩ := (v381367 C).model.w344779 y h
  exact Finset.sum_pos' (fun _ _ => by positivity) ⟨T, m, Finset.prod_pos fun i a => div_pos
    (norm_pos_iff.2 (Finset.prod_ne_zero_iff.1 n i a)) (norm_pos_iff.2 ((v381367 C).model.ne y h))⟩
theorem low (w222759 : H.w878357) (sys : w777587) (w976714 : w790329) (h : D.v463352 D α) (t : ℝ) :
    ∃ c : ℝ, ∀ y ∈ D.X, 0 ≤ t → exp (-t) ≤ w644468 C (v481252 D α y) → exp (-c) ≤ w644468 C y := by
  obtain ⟨c, w222759⟩ := w222759 D C
  obtain ⟨c', o, lw⟩ := w384949.w004245 sys w976714 (v381367 C)
  obtain ⟨a, M, 𝒜, M0, -, lv, fa⟩ := v080436.w706403 D (∏ p : _ × _, (α⁻¹ p.1 p.2).den) (Finset.prod_pos fun _ _ => Rat.den_pos _)
  obtain ⟨-, ⟨q, -, lv⟩, -⟩ := lv M M0 dvd_rfl
  obtain ⟨K, k⟩ := Finite.exists_le fun p : _ × _ × _ => |(𝒜 p.1 p.2.1 p.2.2 : ℝ)|
  refine ⟨c' * (1 + D.n * (|K| * (c * (1 + t)))), fun y m t0 e => ?_⟩
  obtain ⟨γ, g, n⟩ := w222759 _ (v080436.w430380 h m) t t0 e
  obtain ⟨i, δ, d, e⟩ := fa _ (w384949.w834391 ⟨v080436.w886663 h, fun i j => Finset.dvd_prod_of_mem (fun p : _ × _ => (α⁻¹ p.1 p.2).den) (Finset.mem_univ (i, j))⟩ (v783488.w851393.w206181 (inv_mem g)))
  have m' := v080436.w430380 (lv i).1.1 (v783488.w851393.w893910 (v783488.w851393.w206181 g) (v080436.w430380 h m))
  have e' : y = v089970 δ (v481252 D (𝒜 i) (v089970 γ (v481252 D α y))) := by
    rw [← v080436.w442933 δ, ← v080436.w873907, ← e, ← w384949.w442933, mul_assoc, show w430843 γ⁻¹ * w430843 γ = 1 from (L.w619373 (R := ℚ) γ).2, mul_one,
      ← v080436.w873907, nonsing_inv_mul _ (v080436.w823828 h), v080436.w129485]
  refine (exp_le_exp.2 (neg_le_neg ?_)).trans ((lw _ m').trans_eq ((w384949.w004847 (v381367 C) m' d).symm.trans (congrArg _ e'.symm)))
  have := (w063210 (abs_nonneg K) fun a b => (k (i, a, b)).trans (le_abs_self K)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left n (abs_nonneg K)) D.n.cast_nonneg)
  gcongr
theorem ev (c : ℝ) : ∀ᶠ s in atTop, ∀ x, exp (-c) ≤ x → (r : ℝ) ≤ s * x := (eventually_ge_atTop (r * exp c)).mono fun s l x h =>
  le_trans (by rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]) (mul_le_mul l h (exp_pos _).le (le_trans (by positivity) l))
theorem w566737 (g : w265480 F) (s : w524132 R) (j : ℕ) {x : ℕ} (h : x ≤ w060607.w857491 (w060607.w857491 (F^[j] R))) : x ≤ F^[j + 1] R :=
  h.trans ((w060607.w461592 (k := 2) (s.trans (J.w844177 g j.zero_le R))).trans (w283641 g R))

theorem v501544 (w222759 : H.w878357) (sys : w777587) (w976714 : w790329) (g : w265480 F) (nm : w451509 F S) : v931748 (w733626 F) S := fun D R b s l α a y m => by
  have n := nm.nm D 3 R s (w043570 s.1)
  have B := (w099830 g s 1).1
  have G := nm.w779923 D D α 0 3 3 R s s (w043570 s.1) (w043570 s.1) a.2 (fun _ => w060607.w031921 (le_trans (by decide) s.1)) (v182749 a.1)
  simp only [add_zero] at G
  set C := S.C D
  have o := v585129 C (v080436.w430380 a.1 m)
  have w841389 : (C.r 3 : ℝ) ≤ (F^[9] R : ℕ) := Nat.cast_le.2 (n.r.trans (J.w844177 g (a := 1) (by omega) R))
  have k := w258362 (w693945.w641148 B) (w726233 (C.𝒯 3) B n.r G).1 (fun t => ?_) (fun t t' u _ l h v e d => h v e (w253816 l d))
    (b := F^[9] R) (w693945.w400815.le.trans (w283641 g R)) (by positivity) (fin o ((le n.one o).trans w841389) ((w566737 g s.1 9 (w060607.v904578
      (le_trans (by nlinarith) (w060607.v032406 _)) (w060607.v904578 le_rfl le_rfl))).trans (w298627 g l))) _
    ⟨y, m, 1, 1, one_ne_zero, one_ne_zero, rfl⟩ ((w501786 one_ne_zero).2 (w863036 n.one o (w841389.trans (div_mul_cancel₀ _ o.ne').ge)))
  · have k := w382639 ((v381367 C).model.ne y m) ((w501786 one_ne_zero).1 k)
    rw [← inv_div, inv_pow]
    exact (inv_le_iff_one_le_mul₀' k.1).2 k.2
  · obtain ⟨c, h⟩ := low C w222759 sys w976714 a.1 t
    filter_upwards [ev (r := C.r 3) c]
    rintro u e _ ⟨x, m, v, v', z, z', rfl⟩ d
    have k := w382639 ((v381367 C).model.ne _ (v080436.w430380 a.1 m)) ((w501786 z').1 d)
    exact (w501786 z).2 (w863036 n.one (v585129 C m) (e _ (h x m k.1.le (w222813 k.1 k.2))))

theorem lo (g : w265480 F) (nm : w451509 F S) (nu : w245590 F S) (he : v931748 F S) (w345994 : w176990 F) (iso : w007594 F) (cm : w296332 F) (w144888 : w190024 F) (cn : w240050 F) :
    w174256 (w733626 F) S := fun D R b s l y m => by
  have n := nm.nm D 3 R s (w043570 s.1)
  obtain ⟨k, w456038, -, -, w357546, -⟩ := n.bs
  obtain ⟨z, w965372, w276667, zc⟩ := cm.at g s 0 1
  obtain ⟨γ, hγ, a, cs, t, t0, x, w890725, tr⟩ := w144888.at g s 0 1 (by omega) y m
  have w419095 := (cn.at g s 1 2 (by omega) a cs).sys y m γ (v783488.w851393.w206181 hγ) ⟨t, t0, x, w890725, tr⟩
  replace nu := nu.at g s 0 1
  have s1 := w099830 g s 1
  have B := fun j => (w099830 g s j).1
  have G := nm.w779923 D D 0 z 3 3 _ s1 s1 (w043570 s1.1) (w043570 s1.1) (fun _ _ => w060607.w031921 (le_trans (by decide) s1.1)) w276667
    ⟨fun _ => by simp, ⟨by rw [v556037, mul_zero], zc⟩, fun _ _ => by rw [v556037, zero_mulVec, zero_add]; exact w965372.1⟩
  simp only [v556037, zero_mulVec, zero_add] at G
  set C := S.C D
  have u : ∀ i j, i ≤ j → F^[i] R ≤ F^[j] R := fun i j h => J.w844177 g h R
  have u' : ∀ i j, i ≤ j → ((F^[i] R : ℕ) : ℝ) ≤ (F^[j] R : ℕ) := fun i j h => Nat.cast_le.2 (u i j h)
  have w747348 : ∀ j, 1 ≤ F^[j] R := fun j => le_trans (by decide) (B j)
  have w841389 : (C.r 3 : ℝ) ≤ (F^[9] R : ℕ) := (Nat.cast_le.2 n.r).trans (u' 1 9 (by omega))
  have w698452 : x ∈ w865836 D (F^[1] R) := by obtain ⟨ρ, l, e⟩ := cs.K; exact w580305 l (e ▸ w890725)
  have d := w765904 (w693945.w641148 (B 2)) (w726233 (C.𝒯 3) (B 2) (n.r.trans (u 1 2 (by omega))) G).2 (((ev (r := C.r 3) (-log _)).mono fun v e => by
    rintro _ ⟨-, -, _, _, -, z', rfl⟩
    exact (w501786 z').2 (w863036 n.one (v585129 C w965372.1) (e _ (by rw [neg_neg, exp_log (v585129 C w965372.1)]))))) (b := F^[9] R) (w693945.w400815.le.trans (w283641 g R)) le_rfl _
    ⟨y, m, 1, 1, one_ne_zero, one_ne_zero, rfl⟩
  replace d := w382639 ((v381367 C).model.ne z w965372.1) ((w501786 one_ne_zero).1 d)
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (F^[9] R : ℕ) * ((F^[9] R : ℕ) * ((F^[9] R : ℕ) + 2)) := ⟨_, rfl⟩
  have P : ∀ j ≤ 9, ∀ w : w295602 D.n ℝ, ‖w‖ ≤ (F^[1] R : ℕ) + 1 → v132842 (F^[j] R) w ≤ exp p := fun j h w e =>
    hp ▸ w855738 (by positivity) (u' j 9 h) (by linarith [u' 1 9 (by omega)])
  have Q : ∀ w ∈ w865836 D (F^[1] R), 1 ≤ exp p * ‖C.θ 3 w‖ := fun w e =>
    (nu w e.1).2.trans (mul_le_mul_of_nonneg_right (P 1 (by omega) w (e.2.trans (lt_add_one _).le)) (norm_nonneg _))
  obtain ⟨i, m768693, hi⟩ := w166225 n.one (w222813 d.1 d.2) (Q z w965372) w841389
  obtain ⟨α, a1, a2, a3⟩ : ∃ α, w630828 D (F^[2] R) α ∧ ‖v481252 D α x - x‖ ≤ 1 / (F^[1] R : ℕ) ∧
      exp (-((F^[9] R : ℕ) + (F^[9] R : ℕ) + p + p + 1)) ≤ ‖C.θ 3 (v481252 D α x) i‖ := by
    by_contra! c
    have := hi.trans ((w345994.at g s 1 2 (by omega) k w456038 _ _ (w357546 i) x w698452 (fun α a b => (c α a b).le) z w965372.1).trans
      (mul_le_mul_of_nonneg_left (P 2 (by omega) z (w965372.2.trans (lt_add_one _).le)) (exp_pos _).le))
    rw [← exp_add, exp_le_exp] at this
    linarith
  have w560602 : ‖v481252 D α x‖ ≤ (F^[1] R : ℕ) + 1 := (norm_le_insert' _ x).trans
    (add_le_add w698452.2 (a2.trans ((one_div _).trans_le (Nat.cast_inv_le_one _))))
  obtain ⟨j, w353001, hj⟩ := w166225 n.one (v596482 (w079641 m768693 a3 ((nu _ (v080436.w430380 a1.1 w698452.1)).1.trans (P 1 (by omega) _ w560602)))
    (he.at g s 2 9 (by omega) α a1 x w698452.1) (w747348 9)) (Q x w698452) w841389
  have w493630 := B 9
  obtain ⟨β, c1, c2⟩ := iso.at g s (9 + 1) 11 (by omega) k (w456038.trans (u 1 _ (by omega))) _ 1 a (w026055 cs (u 1 _ (by omega))) (w357546 j)
    (fun w e => (norm_le_pi_norm _ j).trans ((nu w e).1.trans ((w530454 (u 1 _ (by omega))).trans (one_mul _).ge))) x w890725
    (w237472 hj ((v551004 (Nat.ofNat_le_cast.2 w493630) hp).trans (Nat.cast_pow _ 5).ge) (w566737 g s.1 9 (w060607.v049081
      (le_trans (le_trans (by decide) w493630) ((w060607.w962675 _).trans le_self_add))
      ((w060607.v049081 le_self_add (le_trans (le_trans (by decide) w493630) le_self_add)).trans le_self_add)))) t t0 _ tr
  have e1 : ((F^[11] R : ℕ) : ℝ) + 1 ≤ (F^[11 + 1] R : ℕ) := by
    exact_mod_cast w566737 g s.1 11 (le_trans (le_trans (by nlinarith) (w060607.v032406 _)) (w060607.w962675 _))
  have e2 := (w063210 (y := v089970 γ y) (Nat.cast_nonneg _) fun i j => le_trans (by simpa using (v783589.w085240 _ _ (K.P.w174985 (Rat.castHom ℂ) (c1.2 i j))).1) e1).trans
    (mul_le_mul_of_nonneg_right ((Nat.cast_le.2 s.2.1.1).trans (u' 0 (11 + 1) (by omega))) (by positivity))
  rw [one_mul] at c2
  have w694113 := v596482 (w079641 w353001 (le_trans (exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (u' 11 (11 + 1) (by omega)) (by positivity)))) c2)
    ((nu _ (v080436.w430380 c1.1 tr.1)).1.trans (w855738 (by positivity) (u' 1 (11 + 1) (by omega)) (add_le_add le_rfl e2)))) (he.at g s 11 (11 + 1) (by omega) β c1 _ tr.1) (w747348 _)
  refine (exp_le_exp.2 (neg_le_neg ((w570428 (Nat.ofNat_le_cast.2 (B _)) (norm_nonneg y) (w419095.trans
    (mul_le_mul_of_nonneg_right (u' 2 _ (by omega)) (by positivity)))).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))))).trans
    (w694113.trans_eq (w384949.w004847 (v381367 C) m hγ))
  exact_mod_cast (w566737 g s.1 (11 + 1) ((w060607.v049081 le_self_add (le_trans (le_trans (by decide) (B _)) le_self_add)).trans (w060607.w962675 _))).trans (w298627 g l)

end w399838.w276988.w038516
