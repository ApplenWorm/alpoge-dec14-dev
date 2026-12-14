import P.M73150

set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w570399
open Matrix w380013 w380013.w559729
open w692049 (w555103)
open Lie (v298013)
open w476069 (G w681938 w753623)
open Ideal (span)
open Ideal.Quotient (mk)
variable {n l p c k : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {Λ : w476069.v574918 l} {A B : Type} [CommRing A] [CommRing B] {g g' g'' : w427199 n A}
variable {m : ℕ} {R : Type} [CommRing R] {φ : A →+* A} {u u' : w427199 n A}

theorem w381010 {a : w151962 n m R} {ψ : B →+* B} {x : R →+* A} (h : w664428 p H a φ x g) (f : A →+* B) (e : f.comp φ = ψ.comp f) :
    w664428 p H a ψ (f.comp x) (g.map f) := by
  obtain ⟨Y, ⟨h1, q, h2, h3⟩, rfl⟩ := h
  rw [w664428, ← RingHom.comp_assoc x f ψ, ← e]
  refine ⟨Y.map f, ⟨fun r => Set.mem_of_eq_of_mem (map_sub f _ _).symm (pm f (h1 r)), fun J => f (q J), fun J => by simpa using congrArg f (h2 J),
    fun k => (h3 k).mono fun N h i j => ?_⟩, Matrix.map_mul⟩
  simpa [Matrix.sum_apply] using w442963.w015248 (pm f) (h i j)
theorem w165959 (d : IsUnit u.det) (e : g * u = g' * u) : g = g' := ((isUnit_iff_isUnit_det _).2 d).mul_right_cancel e
theorem w878146 (d : w927134 A) (x : w295602 n A) : (ad H.L A x).map d = ad H.L A (d ∘ x) := Matrix.ext fun i j => by
  simp [w158843, mul_comm]
theorem w349983 (γ : w753623 H A) (a : v298013 H.L g) (d : w927134 A) : ∃ y, g⁻¹ * g.map d = ad H.L A y := γ.tow161820.v668078 fun i => by
  have v := w433939 (w743603.2 a)
  have z : d ∘ (Pi.single i 1 : w295602 n A) = 0 := funext fun j => by by_cases e : j = i <;> simp [e]
  have y : d ∘ (g *ᵥ Pi.single i 1) = g.map d *ᵥ Pi.single i 1 := funext fun j => by simp
  have := congrArg (·.map d) (a.2 (Pi.single i 1))
  simp only [w683508, w878146, z, y, L.w611040, mul_zero, add_zero] at this
  rw [← mulVec_mulVec, L.w954675.w819044 (w860305 (w743603.2 a)).1.2 (nonsing_inv_mul _ v), mul_assoc, mul_assoc, this,
    L.w954675.w819044 a.2 (mul_nonsing_inv _ v), mul_add, mul_assoc, mul_assoc, nonsing_inv_mul_cancel_left _ _ v, add_sub_cancel_right]
theorem v386819 (γ : w753623 H A) (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) {b : w151962 n m A} (o : b.v364617 p H μ ⊤)
    (ch : ∀ (x : A →+* A) (d : w927134 A) f, d (x f) = ∑ i, x (b.d i f) * d (x (b.t i))) (a : v298013 H.L g) (f : w925180 H μ g)
    (wn : w102026 p H μ ⊤ g') (e : w697109 b.φ b.G g' g) : ∃ A', w151962.v364617 p H μ ⊤ ⟨b.t, b.d, A', b.φ, g'⟩ ∧
      ∀ (x : A →+* A) d, w373940 H b ⟨b.t, b.d, A', b.φ, g'⟩ d x x (g.map x) := by
  have v := w433939 (w743603.2 a)
  choose y hy using fun i => w349983 γ a (b.d i)
  have E : ∀ i, g.map (b.d i) + g * ad H.L A (b.A i) = ad H.L A (g *ᵥ (y i + b.A i)) * g := fun i => by
    rw [← a.2, L.w512220, ← hy, mul_add, mul_nonsing_inv_cancel_left _ _ v]
  have w326116 : ∀ (x : A →+* A) d, w373940 H b ⟨b.t, b.d, fun i => g *ᵥ (y i + b.A i), b.φ, g'⟩ d x x (g.map x) := fun x d => by
    have : (g.map x).map d = ∑ j, d (x (b.t j)) • (g.map (b.d j)).map x := Matrix.ext fun r s => by
      rw [Matrix.sum_apply]; exact (ch x d _).trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
    rw [w373940, this, L.w963047, L.w963047, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrArg (·.map x) (E j)
    simp only [Matrix.map_add _ (map_add x), Matrix.map_mul, ← w600122] at this
    rw [L.w758509, L.w758509, mul_smul_comm, smul_mul_assoc, ← smul_add]
    exact congrArg _ this
  refine ⟨fun i => g *ᵥ (y i + b.A i), ⟨o.pad, o.w368920, o.dt, fun _ _ _ => trivial, fun i j => congrFun (sub_eq_zero.1 (γ.tow161820.inj
    (y := b.d i ∘ (g *ᵥ (y j + b.A j)) - b.d j ∘ (g *ᵥ (y i + b.A i)) - _) ?_)), ?_, fun i => w165959 v ?_, wn⟩, w326116⟩
  · rw [L.w550753, L.w550753, L.w343292, ← w878146, ← w878146, sub_eq_zero]
    refine w165959 v (w177493 (fun x => sub_eq_zero.1 ((Derivation.commutator_apply x).symm.trans ((ch (.id A) _ x).trans
      (Finset.sum_eq_zero fun r _ => ?_)))) (E i) (E j) ?_)
    · simp [Derivation.commutator_apply, o.dt, apply_ite (b.d i), apply_ite (b.d j)]
    · rw [w878146, w878146, ← L.w343292, ← L.w550753]; exact congrArg _ (funext (o.w642268 i j))
  · obtain ⟨ε, hε⟩ := o.w076561
    have w942729 : ∀ (x : w295602 n A) j, ∑ r, g (ε j) (ε r) * x (ε r) = ∑ s, g (ε j) s * x s := fun x j =>
      Fintype.sum_of_injective (fun r => (ε r).1) (Subtype.val_injective.comp ε.injective) _ _ (fun s z => by
        rw [f _ s ((ε j).2.1.trans_lt (lt_of_le_of_ne (abs_le.1 (w s)).1 fun t =>
          z ⟨ε.symm ⟨s, t.symm, trivial⟩, by simp⟩)), zero_mul]) fun _ => rfl
    have : (of fun i j => (g *ᵥ (y i + b.A i)) (ε j).1) = (of fun i j => b.A i (ε j).1) * (of fun i j => g (ε i) (ε j))ᵀ :=
      Matrix.ext fun i j => (w942729 _ j).symm.trans (Finset.sum_congr rfl fun r _ => by
        have w660904 : ad H.L A (y i) ∈ w681938 H A (v585129 μ) := by
          rw [← hy]
          exact w601614.2 (w801746.1 (w318516 (v165967 f v) fun r s z => (congrArg (b.d i) (f r s z)).trans (map_zero _)))
        rw [Pi.add_apply, γ.tow161820.v928440 w660904 (i := ε r) fun z => absurd (le_of_le_of_eq z (ε r).2.1 : (0 : ℤ) ≤ -1) (by omega), zero_add]
        exact mul_comm _ _)
    refine ⟨ε, (congrArg (fun M => IsUnit (det M)) this).mpr ?_⟩
    rw [det_mul, det_transpose]
    refine hε.mul (isUnit_det_of_right_inverse (B := of fun i j => g⁻¹ (ε i) (ε j))
      (Matrix.ext fun i j => (w942729 (g⁻¹ · (ε j)) i).trans ((congrFun₂ (mul_nonsing_inv g v) _ _).trans ?_)))
    simp [one_apply, Subtype.val_inj]
  · show (g'.map (b.d i) + g' * ad H.L A (g *ᵥ (y i + b.A i))) * g = _ * g' * g
    rw [← w394610 (E i), mul_assoc _ g' g, show g' * g = _ from e, w394610 (o.flat i), ← mul_assoc]
    exact congrArg (· * b.G) (w326116 b.φ (b.d i))

theorem w356125 (a : w231902 H (w476069.w095070 ⊤ μ) g) : w237790 p H μ A * g = g * w237790 p H μ A := Matrix.ext fun i j => by
  rw [w237790, diagonal_mul, mul_diagonal, mul_comm]
  by_cases z : g i j = 0
  · rw [z, zero_mul, zero_mul]
  · rw [sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (w844146.1 (a.2 i j z)))]
theorem w710962 (a : w231902 H (w476069.w095070 ⊤ μ) g) : w925180 H μ g := w801746.2 fun i j z => (w844146.1 (a.2 i j z)).ge
theorem w528111 : w925180 H μ (w237790 p H μ A) := w801746.2 (w752984 (zero_mem _) _)
theorem w561670 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (P : w590302 p A) (a : w231902 H (w476069.w095070 ⊤ μ) u) (a' : w231902 H (w476069.w095070 ⊤ μ) u') (f : w925180 H μ g)
    (e : w697109 φ (w237790 p H μ A * u) (w237790 p H μ A * u') g) : w467740 H (w476069.w095070 ⊤ μ) g := by
  have e' : w237790 p H μ A * g = u'⁻¹ * (g.map φ * u) * w237790 p H μ A := by
    rw [mul_assoc, mul_assoc, ← w356125 a, ← e, w356125 a', mul_assoc, nonsing_inv_mul_cancel_left _ _ (w433939 a')]
  have : ∀ N, g.map (mk (span {(p : A) ^ N})) ∈ w681938 H _ (w476069.w095070 ⊤ μ) := fun N => by
    induction N with
    | zero => exact fun _ _ _ => Ideal.Quotient.eq_zero_iff_mem.2 (by simp)
    | succ N ih =>
      have x : (u'⁻¹ * (g.map φ * u)).map (mk (span {(p : A) ^ N})) ∈ w681938 H _ (w476069.w095070 ⊤ μ) := by
        rw [Matrix.map_mul, Matrix.map_mul]
        refine w476069.w680974 (w601614.2 (w179757 (w860305 a') _).2) (w476069.w680974 (S := w476069.w095070 ⊤ μ) (fun i j z => ?_) (w601614.2 (w179757 a _).2)
          fun _ x _ => add_mem x) fun _ x _ => add_mem x
        exact Ideal.Quotient.eq_zero_iff_dvd _ _ |>.2 (by simpa using map_dvd φ ((Ideal.Quotient.eq_zero_iff_dvd _ _).1 (ih i j z)))
      refine fun i j z => (Ideal.Quotient.eq_zero_iff_dvd _ _).2 ?_
      rcases lt_or_gt_of_ne fun t : H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ => z (w844146.2 (by rw [sub_dotProduct, t, sub_self])) with t | t
      · rw [f i j t]; exact dvd_zero _
      obtain ⟨s, hs⟩ := (Ideal.Quotient.eq_zero_iff_dvd _ _).1 (x i j z)
      obtain ⟨r, hr⟩ : ∃ r, (1 - H.wt j ⬝ᵥ μ).toNat = (1 - H.wt i ⬝ᵥ μ).toNat + r + 1 :=
        Nat.exists_eq_add_of_lt (by have := (abs_le.1 (w i)).2; omega)
      have := congrFun₂ e' i j
      rw [w237790, diagonal_mul, mul_diagonal, hs, hr] at this
      exact ⟨s * p ^ r, (P.1.pow _).left (this.trans (by ring))⟩
  exact w601614.1 fun i j z => v840495 P fun N => this N i j z
theorem w405014 (P : w590302 p A) {M : Ideal A} (h : M.IsMaximal) : (p : A) ∈ M := Ideal.mem_sInf.1 (v511422 P) ⟨bot_le, h⟩
theorem w646542 (hp : p.Prime) (hc : c < p) (κ : w313887 H c) (σ : B →+* B) (Q : w590302 p B) (m : (w584435 p B).IsMaximal) (j : B →+* A) (P : w590302 p A)
    (q : (w584435 p A).IsPrime) (a : w231902 H (w476069.w095070 ⊤ μ) g) (o : w060560 H g) {z : w427199 n ℤ} (e : w686899 p (k + 1) g (z.map (Int.castRingHom A))) :
    ∃ g' ∈ w619142 H μ σ, w686899 p (k + 1) g (g'.map j) := by
  obtain ⟨P₀, s⟩ := w962185 σ Q.1 Q.2
  have γ := (κ.w858857 _ (w858303 hp hc (v511422 P₀))).1
  let τ := j.comp (σ.eqLocus (.id B)).subtype
  have w622489 : (z.map (Int.castRingHom _)).map τ = z.map (Int.castRingHom A) := Matrix.ext fun _ _ => map_intCast τ _
  obtain ⟨x, b, e'⟩ := w604658 (Λ := w476069.w095070 ⊤ μ) (k := k) (g := z.map (Int.castRingHom _)) γ P₀ ((w742278 (γ.map (mk _))).1 fun t => by
    have := (w742278 ((γ.map τ).map (mk _))).2 (w538806.1 e ▸ w179757 a _) t
    rw [w149166, ← w622489, w149166] at this
    rw [w149166]
    exact Matrix.ext fun r r' => (Ideal.Quotient.eq_zero_iff_dvd _ _).2 (s _ _ (w022269 (f := j) m q.ne_top P.1 _ _
      ((Ideal.Quotient.eq_zero_iff_dvd _ _).1 (congrFun₂ this r r')))))
  have e2 : w686899 p (k + 1) g (x.map τ) := w861308 e (w622489 ▸ w839970 (w745825 e' τ))
  have : IsLocalRing B := .of_unique_max_ideal ⟨_, m, fun M h =>
    (m.eq_of_le h.ne_top ((Ideal.span_singleton_le_iff_mem _).2 (w405014 Q h))).symm⟩
  have v := w858303 hp hc (v511422 Q)
  obtain ⟨F, _, _, f, hf⟩ := w809121 _ q
  have b' := w179757 b (σ.eqLocus (.id B)).subtype
  refine ⟨_, ⟨w499190 (κ.w858857 B v).1 (κ.w858857 B v).2 (κ.loc B v _ b'.1 F (f.comp j) ?_) b', Matrix.ext fun r r' => (x r r').2⟩, e2⟩
  have := o.2 F f
  rwa [w391789 e2 ((map_natCast f p).symm.trans (hf.ge (Ideal.mem_span_singleton_self _)))] at this
theorem v252668 (hp : p.Prime) (hc : c < p) (κ : w313887 H c) (P : w590302 p A) (a : v298013 H.L g) {ε : Fin m → A}
    (o : CompleteOrthogonalIdempotents ε) (q : ∀ i, (span {(p : A), 1 - ε i}).IsPrime) : ∃ η : A, η * η = η ∧
      ∀ (F : Type) [Field F] (f : A →+* F), (f η ≠ 0 → g.map f ∈ G H ⊤ ⊤) ∧ ((p : F) = 0 → g.map f ∈ G H ⊤ ⊤ → f η ≠ 0) := by
  classical
  have v := w858303 hp hc (v511422 P)
  let s := Finset.univ.filter fun i => ∃ (F : Type) (_ : Field F) (f : A →+* F), (p : F) = 0 ∧ f (ε i) ≠ 0 ∧ g.map f ∈ G H ⊤ ⊤
  have t : ∀ {F : Type} [Field F] (f : A →+* F) {i}, f (ε i) ≠ 0 → f (1 - ε i) = 0 := fun f i z =>
    (mul_eq_zero.1 (by rw [← map_mul, (o.idem i).mul_one_sub_self, map_zero])).resolve_left z
  have t' : ∀ {F : Type} [Field F] (f : A →+* F) {i}, f p = 0 → f (1 - ε i) = 0 → span {(p : A), 1 - ε i} ≤ RingHom.ker f :=
    fun f i x y => Ideal.span_le.2 (Set.pair_subset x y)
  refine ⟨∑ i ∈ s, ε i, o.isIdempotentElem_sum, fun F _ f => ⟨fun z => ?_, fun z h e => ?_⟩⟩
  · obtain ⟨i, hi, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero (map_sum f ε s ▸ z)
    obtain ⟨F₀, _, f₀, x1, w838305, w862646⟩ := (Finset.mem_filter.1 hi).2
    obtain ⟨M, hM, le⟩ := Ideal.exists_le_maximal _ (RingHom.ker_isPrime f).ne_top
    obtain ⟨F₁, _, _, f₁, rfl⟩ := w809121 M hM.isPrime
    exact κ.w844389 v a (RingHom.ker_isPrime f) le (fun _ => id)
      (κ.w844389 v a (q i) (t' f₀ ((map_natCast f₀ p).trans x1) (t f₀ w838305)) (t' f₁ (w405014 P hM) (le (t f z))) w862646)
  · obtain ⟨i, -, x⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := fun i => f (ε i))
      (by rw [← map_sum, o.complete, map_one]; exact one_ne_zero)
    exact x (by rw [← o.mul_sum_of_mem (s := s) (Finset.mem_filter.2 ⟨Finset.mem_univ i, F, _, f, z, x, h⟩), map_mul, e, mul_zero])

end w581521.w556393.w570399
