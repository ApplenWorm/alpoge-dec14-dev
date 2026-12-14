import P.M34963
import P.M48371
import P.M17061
import P.M70542
import P.M50717
import P.M43568

set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w570399
open Matrix w380013 w380013.w559729 w786757
open w692049 (w555103)
open w476069.v011509 (v157470 w150603)
open w933418 (v083616 v159054)
open LT.A (w509195)
variable {n p : ℕ} {A B : Type} [CommRing A] [CommRing B]

theorem w946298 (w : w460388) (e : Loc p) : w584435 p e.W = IsLocalRing.maximalIdeal e.W := by
  obtain ⟨-, h, d⟩ := (w.2 p e).1
  exact (congrArg (fun a => Ideal.span {a}) (Subtype.ext e.hϖ.symm)).trans d.symm
theorem v565840 (w : w460388) (e : Loc p) : v583964 p e.ι := by
  obtain ⟨-, P, -, -, -, -, r, -⟩ := w.2 p e
  have loc : ∀ a, IsUnit (e.ι a) → IsUnit a := fun a u => by
    obtain ⟨y, hy⟩ := u.exists_right_inv
    have t : (a.1.1 : ℂ) * y = 1 := congrArg Subtype.val hy
    exact .of_mul_eq_one ⟨a.1⁻¹, show (a.1.1 : ℂ)⁻¹ ∈ e.w.V from (inv_eq_of_mul_eq_one_right t).symm ▸ y.2⟩
      (Subtype.ext (mul_inv_cancel₀ fun z => left_ne_zero_of_mul_eq_one t (congrArg Subtype.val z)))
  refine ⟨e.v.hp.1, P.2, fun a => ?_, loc, fun x => (r x).imp fun a h u => ?_, fun a b h =>
    Subtype.ext (Subtype.ext (congrArg Subtype.val h :))⟩
  · exact Ideal.mem_span_singleton.symm.trans ((SetLike.ext_iff.1 (w946298 w e) a).trans (not_congr ⟨fun u => u.map e.ι, loc a⟩))
  · obtain ⟨y, hy⟩ := u.exists_right_inv
    have := (e.v.ν.map_mul _ _).symm.trans ((congrArg (fun z : e.w.V => e.v.ν z.1) hy).trans e.v.ν.map_one)
    exact (mul_lt_one_of_nonneg_of_lt_one_left (e.v.ν.nonneg _) h ((e.w285451 _).1 y.2)).ne this
theorem w818208 (w : w460388) : w586316 := ⟨fun _ h => (w735070 h).imp fun _ h p e o => h p _ _ _ (v565840 w e) o, fun p e o =>
  ⟨fun x k f => w120045 e.v.hp.1 (w.2 p e).2.1.1 (w.2 p e).2.2.2.1 (.id _) (w946298 w e ▸ inferInstance : (w584435 p e.W).IsPrime) k x
    (by rw [f, sub_self]; exact dvd_zero _), fun _ _ _ => (v565840 w e).v261820 o, (v565840 w e).zeta (w.2 p e).2.2.2.1⟩⟩

theorem v343061 (a2 : w810138.F.w410957) {g : w427199 n ℂ} (h : ∀ σ : w509195, g.map σ = g) : ∃ θ, v083616 θ = g := by
  choose θ t using fun i j => LT.A.w223935 a2 fun σ => congrFun₂ (h σ) i j
  exact ⟨of θ, Matrix.ext t⟩
theorem w430027 {L : w148367 n} {g : w427199 n A} (τ : A →+* B) (i : Function.Injective τ) (h : w581521.L.w954675 L (g.map τ)) : w581521.L.w954675 L g := fun x => by
  have a : ∀ v, (ad L A v).map τ = ad L B (τ ∘ v) := fun v => Matrix.ext fun _ _ => by simp [ad, Matrix.sum_apply]
  exact Matrix.map_injective i (show (g * _).map τ = (_ * g).map τ by rw [Matrix.map_mul, Matrix.map_mul, a, a, h, w045393])
theorem w195050 (a2 : w810138.F.w410957) : w187849 := fun D p v g g' y hy hp hm e fx gy hV => by
  have t : ∀ θ θ' : w427199 D.n ℚ, L.w954675 D.L (v083616 θ) → θ * θ' = 1 → v083616 θ *ᵥ v337716 y = v337716 y → D.Hom D θ ∧ v159054 θ y = y := fun θ θ' a b c => by
    have q : (θ.map (Rat.castHom ℝ)).map Complex.ofRealHom = v083616 θ := Matrix.ext fun _ _ => Complex.ofReal_ratCast _
    have f : v159054 θ y = y := funext fun i => Complex.ofReal_injective
      (congrFun ((L.w801708 _ y).trans ((congrArg (· *ᵥ v337716 y) q).trans c)) i)
    exact ⟨⟨w430027 (Rat.castHom ℂ) Rat.cast_injective a, fun x hx => R.w407083 (g' := θ'.map (Rat.castHom ℝ))
      (w430027 Complex.ofRealHom Complex.ofReal_injective (q ▸ a)) ((Matrix.map_mul (f := Rat.castHom ℝ)).symm.trans (by
        rw [b]; exact Matrix.map_one _ (map_zero _) (map_one _))) (connectedComponentIn_subset _ _ hy) (Set.mem_of_eq_of_mem f hy)
      ((connectedComponentIn_eq hy).le hx)⟩, f⟩
  obtain ⟨θ', rfl⟩ := v343061 a2 (g := g') fun σ => right_inv_eq_right_inv (A := g) (by
    rw [← fx σ, ← Matrix.map_mul, e]; exact Matrix.map_one _ (map_zero σ) (map_one σ)) e
  obtain ⟨θ, rfl⟩ := v343061 a2 fx
  have e' : θ * θ' = 1 := Matrix.map_injective (Rat.cast_injective (α := ℂ)) ((Matrix.map_mul (f := Rat.castHom ℂ)).trans
    (e.trans (Matrix.map_one _ Rat.cast_zero Rat.cast_one).symm))
  have c : (∏ s : Fin D.n × Fin D.n, (θ s.1 s.2).den * (θ' s.2 s.1).den).Coprime p :=
    .prod_left fun s _ => (w993876 hp v.lt (hV _ _).1).mul_left (w993876 hp v.lt (hV _ _).2)
  have w807418 : ∀ (q : ℚ) (d : ℕ), q.den ∣ d → (d * q).den = 1 := fun q d ⟨r, h⟩ => by
    rw [show d * q = (r * q.num : ℤ) by rw [h]; push_cast; rw [← q.mul_den_eq_num]; ring, Rat.den_intCast]
  have w269440 := fun i j => Finset.dvd_prod_of_mem (fun s : Fin D.n × Fin D.n => (θ s.1 s.2).den * (θ' s.2 s.1).den)
    (Finset.mem_univ (i, j))
  exact ⟨θ, rfl, ⟨_, c, Finset.prod_pos fun _ _ => mul_pos (Rat.den_pos _) (Rat.den_pos _), (t θ θ' hm e' gy).1, θ',
    (t θ' θ (hm.v308409 e) (mul_eq_one_comm.1 e') (by rw [← gy, mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec, gy])).1,
    mul_eq_one_comm.1 e', e', fun i j => ⟨w807418 _ _ (dvd_of_mul_right_dvd (w269440 i j)), w807418 _ _ (dvd_of_mul_left_dvd (w269440 i j))⟩⟩, (t θ θ' hm e' gy).2⟩

theorem w662521 {P d : w427199 n A} (u : IsUnit P.det) (τ : A →+* A) (h : P⁻¹ * P.map τ * d.map τ = d * (P⁻¹ * P.map τ)) :
    (P * d * P⁻¹).map τ = P * d * P⁻¹ := by
  rw [Matrix.map_mul, Matrix.map_mul, w769529 u, ← mul_nonsing_inv_cancel_left P (P.map τ * _) u, ← mul_assoc P⁻¹, h,
    ← mul_assoc, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ (τ.map_det P ▸ u.map τ)]
theorem w676366 {τ : A →+* A} {P : w427199 n A} {x : w295602 n A} (h : P.map τ = P) (h' : ∀ i, τ (x i) = x i) (i) : τ ((P *ᵥ x) i) = (P *ᵥ x) i :=
  (congrFun (w045393 τ P x) i).symm.trans (by rw [h, show τ ∘ x = x from funext h'])
def w500984 (e : Loc p) : e.W →+* ℂ := e.w.V.subtype.comp e.ι
theorem w664341 (e : Loc p) : Function.Injective (w500984 e) := fun _ _ h => Subtype.ext (Subtype.ext h)
theorem w628094 (a2 : w810138.F.w410957) (w788783 : w586316) : w394847 := fun D C g _ => by
  classical
  obtain ⟨-, u, al, -⟩ := g.w763651
  replace u := (isUnit_iff_isUnit_det _).1 u
  choose c hc using fun s : Fin D.n × Fin D.n => w788783.1 _ (al s.1 s.2)
  obtain ⟨c₀, h₀⟩ := w788783.1 g.P₀.det⁻¹ (mem_algebraicClosure_iff.1 (inv_mem (by
    rw [det_apply']
    exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun _ _ => mem_algebraicClosure_iff.2 (al _ _)))))
  refine ⟨∑ s, c s + c₀ + 2, by omega, fun p _ e eg o => ?_⟩
  subst eg
  obtain ⟨P, hP⟩ : ∃ P : w427199 D.n e.W, P.map (w500984 e.toLoc) = e.P₀ := by
    choose P hP using fun i j => hc (i, j) p e.toLoc (by
      have := Finset.single_le_sum (fun s _ => Nat.zero_le (c s)) (Finset.mem_univ (i, j)); omega)
    exact ⟨of P, Matrix.ext hP⟩
  obtain ⟨d, hd⟩ := h₀ p e.toLoc (by omega)
  have v : IsUnit P.det := .of_mul_eq_one d (w664341 _ (by
    rw [map_mul, map_one, RingHom.map_det, RingHom.mapMatrix_apply, hP]
    exact (congrArg _ hd).trans (mul_inv_cancel₀ u.ne_zero)))
  have hP' := (w769529 v (w500984 e.toLoc)).trans (congrArg _ hP)
  have f : P.map e.w836620 = P := Matrix.ext fun i j => w664341 _ ((e.hK.1 _).trans
    ((congrArg e.v.σ (congrFun₂ hP i j)).trans ((e.fix.2.2 i j).trans (congrFun₂ hP i j).symm)))
  refine ⟨⟨P, P⁻¹, hP, hP'⟩, fun J x k w513829 hx => ?_⟩
  choose z hz using fun i => (w788783.2 p e.toLoc (by omega)).1 _ k (w676366 f (fun i => (hx i).1) i)
  obtain ⟨θ, hθ⟩ := v343061 a2 (g := e.P₀ * diagonal (fun i => if i ∈ J then 1 else 0) * e.P₀⁻¹) fun σ => w662521 u σ.toRingHom (by
    rw [diagonal_map (map_zero _)]
    exact w748279.2 fun i j h => by simp [w513829 σ i j h, apply_ite σ])
  refine ⟨θ *ᵥ fun i => z i, fun i => if i ∈ J then (P⁻¹ *ᵥ fun i => z i) i else 0, ?_, fun i => ?_⟩
  · rw [show v337716 (w729349 (θ *ᵥ fun i => z i)) = v083616 θ *ᵥ fun i => z i from funext fun i => by simp [v337716, w729349, mulVec, dotProduct], hθ,
      ← mulVec_mulVec, ← mulVec_mulVec, ← hP']
    refine congrArg _ (funext fun i => ?_)
    rw [mulVec_diagonal, show (fun i => (z i : ℂ)) = w500984 e.toLoc ∘ fun i => z i from funext fun i => (map_intCast _ _).symm, w045393]
    by_cases h : i ∈ J <;> simp [h, w500984]
  by_cases h : i ∈ J
  · simp only [if_pos h]
    refine ⟨w676366 ((w769529 v _).trans (congrArg _ f)) (fun _ => map_intCast _ _) i, fun b => (b h).elim, ?_⟩
    rw [← one_mulVec x, ← nonsing_inv_mul _ v, ← mulVec_mulVec, ← Pi.sub_apply, ← mulVec_sub, mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => (dvd_sub_comm.1 (hz j)).mul_left _
  · simp [h, (hx i).2 h]

end w581521.w556393.w570399
