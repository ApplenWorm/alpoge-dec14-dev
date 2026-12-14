import P.M41225
set_option autoImplicit false
noncomputable section
namespace w581521.w240050.w524098
open Matrix Complex Filter Topology w581521.L w172291 w925456 Polynomial
variable {D : w063846} {e : w427199 D.n ℝ} {π g : w427199 D.n ℚ}

theorem v040221 {R : Type} [CommRing R] {p c : w427199 D.n R} (h : w823596 p) (hc : c ∈ v074069 D R) :
    ∃ b ∈ Algebra.adjoin R (Set.range fun x => ad D.L R (p *ᵥ x)), p * b = p * c :=
  h.v777704 ((Subalgebra.toSubmodule (Algebra.adjoin R (Set.range fun x => ad D.L R (p *ᵥ x)))).map (LinearMap.mulLeft R p))
    ⟨1, Subalgebra.one_mem _, mul_one p⟩
    (fun x => ⟨_, Algebra.subset_adjoin (R := R) ⟨x, rfl⟩, by
      show p * ad D.L R _ = _
      rw [← h.l, ← mul_assoc, h.id]⟩)
    (fun _ _ _ _ ⟨u, u1, w780697⟩ ⟨v, v1, v2⟩ => ⟨u * v, Subalgebra.mul_mem _ u1 v1, by
      rw [← w780697, ← v2]; exact h.mul (Algebra.adjoin_mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩) u1) v⟩) hc
theorem sym {R : Type} [CommRing R] {p : w427199 D.n R} (h : w823596 p) : pᵀ * w825663 D.L R = w825663 D.L R * p := w307637 fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, w891079, w891079, ← h.r, ← h.l, mul_assoc]
theorem w682389 (l : ℝ →ₗ[ℚ] ℚ) (a : w427199 D.n ℚ) : (e * w343542 a).map l = e.map l * a := Matrix.ext fun i j => by
  simp [mul_apply, w343542, mul_comm (e _ _), ← Rat.smul_def, mul_comm (l _)]
theorem w942569 (l : ℝ →ₗ[ℚ] ℚ) (a : w427199 D.n ℚ) : (w343542 a * e).map l = a * e.map l := Matrix.ext fun i j => by
  simp [mul_apply, w343542, ← Rat.smul_def]
theorem w116290 (l : ℝ →ₗ[ℚ] ℚ) (a : w427199 D.n ℚ) : (e.map l * a).trace = l (e * w343542 a).trace := by
  rw [← w682389]; exact (AddMonoidHom.map_trace l _).symm
structure w071842 (e : w427199 D.n ℝ) (π : w427199 D.n ℚ) : Prop where
  w140793 : w705121 D e
  ce : w823596 π
  f670928 : e * w343542 π = e
  z : ∀ v, (∀ y ∈ D.X, ad D.L ℝ y *ᵥ w729349 v = 0) → π *ᵥ v = 0
  inj : ∀ B B', e.map (algebraMap ℝ ℂ) * w246276 ℂ B = e.map (algebraMap ℝ ℂ) * w246276 ℂ B' → π * B = π * B'
theorem v424999 (w924829 : F.w311857) (f670928 : w612598) (w720830 : w348088) (h : w705121 D e) {U : w508236 D.n} (t : D.v970510 U D.y₀) (s : D.v460018 U D.y₀ = D.X) :
    ∃ π, w071842 e π ∧ ∀ v, π *ᵥ v ∈ U := by
  obtain ⟨π, p1, p2, w042049, w182631, w682313⟩ := w980100.w314679 w924829 f670928 w720830 h t s
  exact ⟨π, ⟨h, ⟨(w182631 π 1 (by rw [p2, map_one, mul_one])).trans (mul_one π), fun v => (w682313 v).2.symm, fun v => ((w682313 v).2.trans (w682313 v).1).symm⟩,
    Matrix.map_injective ofReal_injective ((Matrix.map_mul (f := ofRealHom)).trans (by rwa [← w980100.w831575] at p2)),
    fun v k => w042049 v (w980100.w265309 w720830 h k), w182631⟩, p1⟩
theorem w071842.v062926 (h : w071842 e π) (a : w872068 D g) : g * (1 - π) = 1 - π := mulVec_injective (funext fun v => by
  rw [← mulVec_mulVec]
  refine a.2 _ fun y hy => ?_
  have := (h.w140793.2 (w729349 ((1 - π) *ᵥ v))).2 y hy
  rwa [← w506176, mulVec_mulVec _ e, show w343542 (1 - π) = w343542 1 - w343542 π from map_sub (w246276 ℝ) _ _, w261683, mul_sub, mul_one, h.f670928, sub_self,
    zero_mulVec, sub_zero, ← w261683, ← show w343542 (1 - π) = w343542 1 - w343542 π from map_sub (w246276 ℝ) _ _, w506176] at this)
theorem w071842.w067924 (el : w159209) (h : w071842 e π) (a : w872068 D g) : g * π = π * g := by
  have b := w198575 el a
  have k : (1 - π)ᵀ * w825663 D.L ℚ = w825663 D.L ℚ * (1 - π) := by rw [transpose_sub, transpose_one, sub_mul, mul_sub, one_mul, mul_one, sym h.ce]
  have : (1 - π) * g = 1 - π := ((isUnit_iff_isUnit_det _).2 (w084195 D.mem).isUnit).mul_left_cancel (by
    rw [← mul_assoc, ← k]
    conv_lhs => rw [← h.v062926 a, transpose_mul, mul_assoc, mul_assoc, ← mul_assoc gᵀ, w954675.w825663 b.2 (mul_nonsing_inv _ b.1)])
  have := this.trans (h.v062926 a).symm
  rwa [sub_mul, mul_sub, one_mul, mul_one, sub_right_inj, eq_comm] at this
theorem w071842.w388760 (h : w071842 e π) : e.map (algebraMap ℝ ℂ) * w246276 ℂ π = e.map (algebraMap ℝ ℂ) := by
  have := congrArg (algebraMap ℝ ℂ).mapMatrix h.f670928
  rwa [map_mul, show w343542 π = w246276 ℝ π from rfl, w304079] at this

theorem w071842.v253188 (f670928 : w612598) (w720830 : w348088) (w485162 : F.w814132) (h : w071842 e π) : ∀ b ∈ Algebra.adjoin ℚ (Set.range fun x => ad D.L ℚ (π *ᵥ x)),
    (∀ ε ∈ Set.range fun l : ℝ →ₗ[ℚ] ℚ => e.map l, ∀ b' ∈ Algebra.adjoin ℚ (Set.range fun x => ad D.L ℚ (π *ᵥ x)),
      (ε * π * b' * b).trace = 0) → π * b = 0 := fun b hb k => by
  obtain ⟨V, t, s⟩ := v954721 w485162 D
  obtain ⟨e', i, -, -, n⟩ := f670928 D
  rw [← w980100.w939099 w720830 h.w140793 i, ← v179057 h.w140793] at n
  have w229224 := w925456.v276023 w720830 h.w140793
  have m : ∀ b ∈ Algebra.adjoin ℚ (Set.range fun x => ad D.L ℚ (π *ᵥ x)), w343542 b ∈ v074069 D ℝ := fun b hb =>
    w965151 (v074069 D ℝ) (by rintro _ ⟨x, rfl⟩; rw [w355513]; exact w683787 _) hb
  obtain ⟨a, a1, a2⟩ := v040221 w229224 (m b hb)
  let W := Submodule.span ℝ ((fun b => e * w343542 b) '' (Algebra.adjoin ℚ (Set.range fun x => ad D.L ℚ (π *ᵥ x)) : Set (w427199 D.n ℚ)))
  have w : W * W ≤ W := by
    rw [Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨u, u1, rfl⟩, _, ⟨v, v1, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨u * v, mul_mem u1 v1, by simp only [w932100]; exact w229224.mul (m u u1) _⟩
  have := (n V t s).2 a a1 fun c hc => by
    have hc : c ∈ v074069 D ℝ := Algebra.adjoin_mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩) hc
    rw [a2, trace_mul_comm, ← mul_assoc, ← w229224.w067924 hc]
    refine Submodule.span_le (p := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulRight ℝ (w343542 b))) |>.2 ?_
      (w229224.v777704 W (Submodule.subset_span ⟨1, one_mem _, by simp only [w261683, mul_one]⟩)
        (w172291.top (W.comap (LinearMap.mulLeft ℝ e ∘ₗ w447472 D.L ℝ)) (algebraMap ℚ ℝ) fun x => Submodule.subset_span
          ⟨_, Algebra.subset_adjoin ⟨x, rfl⟩, by
            show e * w343542 (ad D.L ℚ _) = e * ad D.L ℝ (w729349 x)
            rw [← h.ce.l, w932100, ← mul_assoc, h.f670928, w691207]⟩) (fun _ _ _ _ u v => w (Submodule.mul_mem_mul u v)) hc)
    rintro _ ⟨u, u1, rfl⟩
    refine (Module.forall_dual_apply_eq_zero_iff ℚ (e * w343542 u * w343542 b).trace).1 fun l => ?_
    rw [← k _ ⟨l, rfl⟩ u u1, mul_assoc (e.map l * π), mul_assoc (e.map l), w116290, w932100, ← mul_assoc, h.f670928, w932100, mul_assoc]
  refine (h.inj b 0 ?_).trans (mul_zero π)
  have := congrArg (algebraMap ℝ ℂ).mapMatrix (a2.symm.trans this)
  rwa [map_mul, show w343542 b = w246276 ℝ b from rfl, w304079, map_zero, ← mul_zero (e.map (algebraMap ℝ ℂ)), ← map_zero (w246276 ℂ)] at this

theorem w071842.v510590 (f670928 : w612598) (w720830 : w348088) (el : w159209) (h : w071842 e π) {δ δ' : w427199 D.n ℚ} {y x} {η : w427199 D.n ℂ} (a : w901829 D δ y x) (a' : w872068 D δ')
    (b : N.v298013 D η) (c : η * e.map ofReal = e.map ofReal * η) (d : (e * w343542 δ').map ofReal * η = η * (e * w343542 δ).map ofReal) :
    ∃ x', w056596 π δ x (π * δ') x' := by
  have w591178 : w823596 (e.map (algebraMap ℝ ℂ)) := (w925456.v276023 w720830 h.w140793).map (algebraMap ℝ ℂ)
  have g1 := v424036 f670928 w720830 el h.w140793 ℂ a.1
  have g2 := v424036 f670928 w720830 el h.w140793 ℂ a'
  have f : ∀ g, (e * w343542 g).map ofReal = e.map (algebraMap ℝ ℂ) * w246276 ℂ g := fun g => by
    rw [← w304079 (F := ℝ)]; exact map_mul (algebraMap ℝ ℂ).mapMatrix _ _
  rw [f, f] at d
  have k := w056596.conj (x := x) w591178 b c (by rw [mul_assoc, g1]) (by rw [mul_assoc, g2]) d (w056596.self w591178 g1.symm)
  have e1 := h.w388760
  have e2 : w246276 ℂ π * e.map (algebraMap ℝ ℂ) = e.map (algebraMap ℝ ℂ) := ((isUnit_iff_isUnit_det _).2 (w084195 D.mem).isUnit).mul_left_cancel (by
    rw [← mul_assoc, ← sym (p := w246276 ℂ π) (h.ce.map (algebraMap ℚ ℂ)), mul_assoc, ← sym w591178, ← mul_assoc, ← transpose_mul, e1])
  have hi := h.inj
  generalize e.map (algebraMap ℝ ℂ) = p at *
  generalize η *ᵥ _ = z at k
  have q : ∀ P, p * aeval (p * w246276 ℂ δ') P = p * w246276 ℂ (aeval (π * δ') P) := fun P => by
    have := w614916 (η := 1) (r := p * w246276 ℂ δ') (r' := w246276 ℂ (π * δ')) (by simp) w591178.id (by rw [mul_assoc, g2]) (by
      rw [map_mul, mul_assoc, g2, ← mul_assoc, ← mul_assoc, e1, e2]) (by
      rw [one_mul, mul_one, map_mul, ← mul_assoc, ← mul_assoc, w591178.id, e1]) P
    rwa [one_mul, mul_one, aeval_algHom_apply] at this
  obtain ⟨P₀, h0⟩ := w727084 a
  obtain ⟨m, m1, w066881⟩ : ∃ m, π * m = m ∧ p * w246276 ℂ m = p * ad D.L ℂ z :=
    ⟨π * aeval (π * δ') P₀, by rw [← mul_assoc, h.ce.id], by rw [map_mul, ← mul_assoc, e1, ← q, (k P₀).2 h0]⟩
  obtain ⟨x', rfl⟩ := w492796 D.mem (δ := m) fun v => by
    have := hi (ad D.L ℚ (m *ᵥ v)) (m * ad D.L ℚ v - ad D.L ℚ v * m) (by
      rw [map_sub, map_mul, map_mul, w355513, w355513, ← w101144, w591178.l, mulVec_mulVec, mul_sub, ← mul_assoc, ← mul_assoc,
        w591178.w067924 (w683787 _), mul_assoc _ p, show (algebraMap ℚ ℂ).mapMatrix m = w246276 ℂ m from rfl, w066881, w591178.l, w343292])
    rwa [h.ce.l, mulVec_mulVec, mul_sub, ← mul_assoc, ← mul_assoc, h.ce.w067924 (w683787 _), mul_assoc _ π, m1] at this
  refine ⟨x', fun P => ⟨fun u => hi _ _ ?_, fun u => hi _ _ (by rw [w066881, (k P).2 u, q])⟩⟩
  have := w614916 (η := 1) (r := ad D.L ℂ z) (r' := w246276 ℂ (ad D.L ℚ x')) (by simp) w591178.id (w591178.w067924 (w683787 _)) (by
    rw [w355513]; exact w591178.w067924 (w683787 _)) (by rw [one_mul, mul_one, w066881]) P
  rwa [one_mul, mul_one, aeval_algHom_apply, ← (k P).1 u] at this
theorem w083278 (K : Type) [CommRing K] [Algebra ℚ K] {α r x x'} (h : w056596 π α x r x') :
    w056596 (w246276 K π) α x (w246276 K r) (algebraMap ℚ K ∘ x') := fun P =>
  ⟨fun u => by rw [← w355513, aeval_algHom_apply, ← map_mul, ← (h P).1 u], fun u => by
    rw [← w355513, aeval_algHom_apply, ← map_mul, ← map_mul, (h P).2 u]⟩

end w581521.w240050.w524098
