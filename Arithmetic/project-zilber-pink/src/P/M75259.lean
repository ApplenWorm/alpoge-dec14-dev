import P.M57783
set_option autoImplicit false
noncomputable section
namespace w581521.w243304.w339835
open MvPowerSeries w581521.w397618 w581521.v169275 w581521.v974137.T
open w581521.w397618.w534253 hiding X ext

theorem v853596 (ge : w802107) (w456816 : w015360) (w582664 : w456900) (w842588 : w256031) : w303082 := by
  intro T m V p G Δ x I τ K k H
  have key : ∀ F ∈ m.A V ⊤, w929671 V Δ x F → ∀ η ∈ Δ, ∀ t : ℂˣ, V.valuation t.1 = 1 → ∀ τ', w082618 m V (t • η • x) I τ' →
      ∀ b, V.valuation (coeff (.single b 1) (τ' F)) < 1 := fun F a h η u t v τ' k' b => by
    have v' : V.valuation t⁻¹.1 = 1 := by rw [Units.val_inv_eq_inv_val, map_inv₀, v, inv_one]
    obtain ⟨σ, s1, s2⟩ := w443571 k'.2.2.1
    rw [← w858263 F, Polynomial.eval_eq_sum_range, map_sum, map_sum]
    refine V.valuation.map_sum_lt one_ne_zero fun j _ => ?_
    have h' : w929671 V Δ x ((T.w868153 F).coeff j) := fun g o s r => by
      have := v241572 (V := V) (P := (T.w868153 F).map (T.ev (s • g • x) : T.R →+* ℂ)) (fun j => by
        rw [Polynomial.coeff_map]; exact m.w321603 (w059429 K k.1 o r).1 _ (m.w022803 a j)) (fun s' r' => by
        rw [Polynomial.eval_map, w075451, ← mul_smul]; exact h g o _ (by rw [Units.val_mul, map_mul, r, r', one_mul])) j
      rwa [Polynomial.coeff_map] at this
    have := (v481252 w582664 G k (σ.comp (T.ρ η : T.R →ₐ[w340002] T.R)) (fun f => (s1 _).trans (T.w231077 ..)) (fun b => (s2 1 _ (w230087 (m.w617143 _))).symm ▸
      (w555594 (S := V.toSubring)).1 (mul_mem (w555594.2 ((K η u).2 _ _ _ k' _)) (w500658 (pow_mem ((V.valuation_le_one_iff _).1 v'.le) _))))
      _).2 (H j _ (((K _ (inv_mem u)).1.1 _).2 (m.w152723 bot_le (m.w022803 a j))) (w230087 (w279595 F j)) (fun y I τ c =>
        w291290 (τ.comp (T.ρ η⁻¹ : T.R →ₐ[w340002] T.R)) ((K _ (inv_mem u)).2 y I τ c) (m.w022803 a j)) (w325534 h' (inv_mem u))) b
    change V.valuation (coeff _ (σ (T.ρ η _))) < 1 at this
    rwa [v074746, s2 j _ (w279595 F j), coeff_mul_C, map_mul, map_pow, v', one_pow, mul_one, ← mul_one ((T.w868153 F).coeff j),
      ← one_pow j (M := T.R)] at this
  obtain ⟨c, hc, u⟩ := k.2.1
  obtain ⟨Θ, hΘ⟩ := w456816 T m V p G c hc I fun e => by simp [e] at u
  let S := {s : Δ × ℂˣ // V.valuation s.2.1 = 1 ∧ V.valuation (T.ev (s.2 • s.1.1 • x) (v674267 m c I)) = 1}
  choose P p1 p2 w042049 using fun s : S => w481399 (w059429 K k.1 s.1.1.2 s.2.1)
  obtain ⟨L, _, χ, c1, c2⟩ := w455979 G.1 (fun b => w470140 m V (I b)) (I := ⨅ s, P s) (Ideal.mem_iInf.2 fun s => (w042049 s _).2 (by
      obtain ⟨_, _, _, _, -, g⟩ := G
      simpa using g.w420516.1))
    (ne_top_of_le_ne_top (p1 ⟨(1, 1), by simp, by simpa using u⟩).ne_top (iInf_le _ _))
    (fun a h => Ideal.mem_iInf.2 fun s => (p1 s).mem_of_pow_mem _ (Ideal.mem_iInf.1 h s)) fun i Q h => Ideal.mem_iInf.2 fun s => by
      obtain ⟨τ', t, -⟩ := hΘ.ev (s.1.2 • s.1.1.1 • x) fun e => by simpa [e] using s.2.2
      have k' : w082618 m V _ I τ' := ⟨w059429 K k.1 s.1.1.2 s.2.1, ⟨c, hc, s.2.2⟩, t⟩
      have := key _ (mul_mem (w202685 G c I) (MvPolynomial.aeval (fun b => w470140 m V (I b)) Q).2) (fun g o s r => by
        have a := m.w321603 (w059429 K k.1 o r).1 _ (w202685 G c I)
        rw [map_mul]
        by_cases e : V.valuation (T.ev (s • g • x) (v674267 m c I)) < 1
        · exact w335847 V e (m.w321603 (w059429 K k.1 o r).1 _ (Subtype.prop _))
        · exact w697145 V a ((w042049 ⟨(⟨g, o⟩, s), r, (w626910 V a).2 e⟩ _).1 (Ideal.mem_iInf.1 h _))) _ s.1.1.2 _ s.2.1 τ' k' i
      rw [map_mul, w230487, t.1, t.1] at this
      have := V.valuation.map_sub_lt this (w697145 V (((w842588 T m V p G _).2 I τ' k' ⟨_, w202685 G c I⟩).1 (.single i 1))
        ((w042049 s _).1 (Ideal.mem_iInf.1 h s)))
      rw [add_sub_cancel_right, map_mul, s.2.2, one_mul] at this
      refine (w042049 s _).2 ((congrArg _ ?_).trans_lt this)
      rw [← t.1]
      exact (w725961 ((τ' : T.R →+* v071449 T ℂ).comp (m.A V ⊤).subtype) (y := fun b => w470140 m V (I b)) t.2 i Q).symm
  exact fun a h => ge T m V p G L χ _ I (fun _ => rfl) (fun a h => c1 a (le_iInf p2 h)) c2 a
    (c1 a (Ideal.mem_iInf.2 fun s => (w042049 s _).2 (h _ s.1.1.2 _ s.2.1)))

end w581521.w243304.w339835
