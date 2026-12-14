import P.M57878
import P.M95497
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace w901613.w101355
open MvPolynomial IntermediateField E291425 Matrix w901613.w546555
open w901613.W (v182749 w413191 w880028 w037886 w051246 w910061 w096168)
open w955610 (w001567)
noncomputable section
variable {κ K W : Type} [Field κ] [IsAlgClosed κ] [CharZero κ] [Field K] [IsAlgClosed K] [CharZero K] [Field W]
  [IsAlgClosed W] [CharZero W] [Algebra κ K] [Algebra K W] [Algebra κ W] [IsScalarTower κ K W]
  {f g : v838904 κ 2} {b m : ℕ} {ι : Fin 3 → w704041 K 1} {q : w704041 K 2} {t : Fin 2 → W} {x x' : Fin 3 → W}

theorem v905798 (h : AlgebraicIndependent κ x) (h' : AlgebraicIndependent κ x') : ∃ τ : W ≃ₐ[κ] W, τ ∘ x = x' :=
  w955610.D.v905798 (by rw [w001567, w001567, (RingHom.injective_iff_ker_eq_bot _).1 h, (RingHom.injective_iff_ker_eq_bot _).1 h'])
theorem w552296 (w : w158966) (d2 : 2 ≤ f.d) (h : AlgebraicIndependent κ x) {Q : w704041 W 2} (m : v251885 f b Q) (e : eval x Q = 0) :
    ∃ l, 0 < l ∧ (∃ x₀, AlgebraicIndependent κ x₀ ∧ (f.pow l).v987712 x₀ = x) ∧ ∀ x', AlgebraicIndependent κ x' →
      (f.pow l).v987712 x' = x → ∃ θ : W →ₐ[κ] W, Function.Bijective θ ∧ θ ∘ x = x' ∧ v182749 θ Q ∣ up W (f.pow l) Q := by
  obtain ⟨φ, hφ⟩ := v905798 (x' := f.v987712 x) h (algebraicIndependent_iff.2 fun A z =>
    (map_eq_zero_iff _ f.w338841).1 (h.eq_zero_of_aeval_eq_zero _ ((f.w506261 x A).trans z)))
  obtain ⟨l, w702372, hl⟩ := (w κ W f d2 b x h).2 φ (congrFun hφ) φ.bijective
  have a : ∀ l, ⇑((φ : W →ₐ[κ] W) ^ l) ∘ x = (f.pow l).v987712 x := fun l => by
    induction l with
    | zero => exact (f.w529610 0 x).symm
    | succ l ih => rw [pow_succ, v838904.w482122, v838904.w755973, ← ih, w806794, ← hφ]; rfl
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : W ≃ₐ[κ] W, (Φ : W →ₐ[κ] W) = (φ : W →ₐ[κ] W) ^ l :=
    ⟨.ofBijective ((φ : W →ₐ[κ] W) ^ l) (by rw [AlgHom.coe_pow]; exact φ.bijective.iterate l), rfl⟩
  have a := a l
  rw [← hΦ] at a hl
  refine ⟨l, w702372, ⟨(Φ.symm : W →ₐ[κ] W) ∘ x, h.map' Φ.symm.injective,
    by rw [w806794, ← a]; exact funext fun i => Φ.symm_apply_apply _⟩, fun x' h' e' => ?_⟩
  obtain ⟨τ, rfl⟩ := v905798 h h'
  have r : ⇑((τ.symm.trans Φ.symm : W ≃ₐ[κ] W) : W →ₐ[κ] W) ∘ x = x := funext fun i => Φ.symm_apply_eq.2
    (τ.symm_apply_eq.2 ((congrFun (e'.symm.trans (w806794 _ (τ : W →ₐ[κ] W) x)) i).trans (congrArg τ (congrFun a i).symm)))
  have := map_dvd (v182749 (τ : W →ₐ[κ] W)) (hl _ (w880028 (σ := (τ.symm.trans Φ.symm : W ≃ₐ[κ] W))
    (τ.symm.trans Φ.symm).bijective m) (by rw [← r, w037886, e, map_zero])).1
  rw [w413191, show v182749 (τ : W →ₐ[κ] W) (map ((Φ : W →ₐ[κ] W) : W →+* W) (v182749 ((τ.symm.trans Φ.symm : W ≃ₐ[κ] W) : W →ₐ[κ] W) Q))
    = Q from MvPolynomial.ext _ _ fun α => by simp [coeff_map], MvPolynomial.map_map] at this
  exact ⟨(τ : W →ₐ[κ] W).comp (τ.symm.trans Φ.symm : W ≃ₐ[κ] W), τ.bijective.comp (τ.symm.trans Φ.symm).bijective,
    funext fun i => congrArg τ (congrFun r i), this⟩

variable (κ) in
def E (s : Fin 2 → W) : w704041 W 1 →ₐ[κ] W := (aeval s).restrictScalars κ
theorem w056253 {A B : Fin 3 → w704041 W 1} (h : ∀ s, E κ s ∘ A = E κ s ∘ B) : A = B :=
  funext fun i => MvPolynomial.funext fun s => congrFun (h s) i
theorem w219978 (A : Fin 2 → w704041 W 1) (s : Fin 2 → W) : (E κ s ∘ fun i => aeval A (ι i)) = v749107 ι fun k => eval s (A k) :=
  funext fun i => comp_aeval_apply A ((aeval s).restrictScalars K) (ι i)
theorem v397461 (I : w763814) (B : w157879) (d2 : 2 ≤ f.d) (p : w682678 m ι q) (w : w353565 f b ι) (ht : AlgebraicIndependent K t) :
    ∃ n, w929671 (W := W) (v749107 ι) (f.pow n).v511422 := by
  obtain ⟨n, ζ, w650935, h⟩ := v179701 (W := W) d2 w 0 one_pos (J := v749107 ι) fun s => by rw [pow_one, v838904.w529610]; rfl
  obtain ⟨Δ, w024994, hΔ⟩ := inj (W := W) I B p
  have U : ∀ z s : Fin 2 → W, (E κ s ∘ fun i => aeval (fun k => (C (z k) * X k : w704041 W 1)) (ι i)) = v749107 ι (z * s) :=
    fun z s => (w219978 _ s).trans (congrArg _ (funext fun k => by simp))
  refine ⟨n, fun s i z => ?_⟩
  rw [← one_mul s, ← U]
  refine v807956 _ _ ((U 1 s).trans (.trans (congrArg _ (funext fun k => ?_)) (U (Pi.mulSingle i ζ) s).symm))
    (w056253 (κ := κ) fun s => by rw [← w806794, ← w806794, U, U, h, one_mul]) fun c => w650935 ?_
  · rcases eq_or_ne k i with rfl | c
    exacts [by simp [z], by simp [c]]
  · have := hΔ t (Pi.mulSingle i ζ * t) (mt (ht.eq_zero_of_aeval_eq_zero _) w024994) (by rw [← U, ← c, U, one_mul])
    rw [Pi.mul_apply, Pi.mul_apply, mul_assoc, mul_assoc, mul_comm (t 1),
      mul_left_inj' (mul_ne_zero (ht.ne_zero 0) (ht.ne_zero 1))] at this
    revert this
    exact (Fin.forall_fin_two (p := fun i => (Pi.mulSingle i ζ : Fin 2 → W) 0 = (Pi.mulSingle i ζ : Fin 2 → W) 1 → ζ = 1)).2
      ⟨by simp, by simp [eq_comm]⟩ i
theorem v044035 (I : w763814) (B : w157879) (w821038 : w158966) (d2 : 2 ≤ f.d) (p : w682678 m ι q) (w : w353565 f b ι)
    (gen : ∀ G : w704041 κ 2, q ∣ map (algebraMap κ K) G → G = 0) (ht : AlgebraicIndependent K t) :
    ∃ (l : ℕ) (Z : Finset (w704041 κ 2)), 0 < l ∧ Z.Nonempty ∧ (∀ G ∈ Z, w042895 G ∧ w929671 (W := W) (v749107 ι) G) ∧
      ∀ y, (∀ G ∈ Z, eval y G = 0) ↔ ∀ G ∈ Z, eval ((f.pow l).v987712 y) G = 0 := by
  have hx : AlgebraicIndependent κ (v749107 ι t) := algebraicIndependent_iff.2 fun H z => by
    obtain ⟨Z, a, c⟩ := w382262 (κ := κ) (v439092 (W := K) (S := Set.univ) p fun _ _ _ => trivial)
    have := ht.eq_zero_of_aeval_eq_zero _ ((comp_aeval_apply ι ((aeval t).restrictScalars κ) H).trans z)
    refine MvPolynomial.funext fun y => (c y (fun G u => ((a G u).1.1 (gen G (((B K m ι q p).1 _ (w096168 _ (a G u).1).1).1
      (MvPolynomial.funext fun s => ?_)))).elim) H ?_).trans (map_zero _).symm
    · exact (aeval_bind₁ s _ _).trans ((aeval_map_algebraMap K _ _).trans
        (((a G u).2 _ ⟨s, trivial, rfl⟩).trans (map_zero _).symm))
    · rintro _ ⟨s, -, rfl⟩
      exact (comp_aeval_apply ι (E κ s) H).symm.trans (by rw [this, map_zero])
  have P0 := (B K m ι q p).2.2.2.1 W
  obtain ⟨l, w702372, ⟨x₀, h0, e0⟩, hl⟩ := w552296 (b := b) w821038 d2 hx ⟨P0.prime, (v489398 P0).1, fun n => by
    obtain ⟨_, ι', q', e, a, p', -, k⟩ := w n
    have := v489398 ((B K _ _ _ p').2.2.2.1 W)
    exact ⟨_, this.1, this.2.trans_le a, ((B W _ _ _ P0).1 _ ((w910061 W (f.pow n)).w047498 this.1).1).1
      (MvPolynomial.funext fun s => (aeval_bind₁ s _ _).trans ((congrArg (eval · _) (w347319 ι s)).trans
        ((w051246 _ _ _).trans (by rw [ev k, on p', map_zero]))))⟩⟩ (on p t)
  obtain ⟨_, ι', q', e, -, p', a, k⟩ := w l
  have e1 : 0 < e := Nat.pos_of_mul_pos_right ((pow_pos f.d_pos l).trans_le a)
  obtain ⟨u, hu⟩ := v485831 e1 t
  have w983981 := fun x' a c => (hl x' a c).elim fun θ d => d.2.1 ▸ v233583 I B d2 p w p' l e1 (ev k) ht hu θ d.1 d.2.2 (d.2.1 ▸ c)
  obtain ⟨Z, w617143, w020316⟩ := w382262 (κ := κ) (v439092 (W := W) (S := {s | ∃ i, s i = 0}) p fun c s a =>
    a.imp fun i z => by rw [Pi.smul_apply, z, smul_zero])
  have vS : ∀ H : w704041 κ 2, (∀ y ∈ v749107 ι '' {s : Fin 2 → W | ∃ i, s i = 0}, aeval y H = 0) ↔ w929671 (W := W) (v749107 ι) H := fun H =>
    Set.forall_mem_image.trans ⟨fun h s i z => h ⟨i, z⟩, fun h s z => z.elim (h s)⟩
  simp only [vS] at w617143 w020316
  obtain ⟨n, hn⟩ := v397461 I B d2 p w ht
  refine ⟨l, Z, w702372, Finset.nonempty_iff_ne_empty.2 fun z => (f.pow n).w258796 (MvPolynomial.funext fun y =>
    (w020316 y (by simp [z]) _ hn).trans (map_zero _).symm), w617143, fun y => ⟨fun h G a => ?_, fun h G a => ?_⟩⟩
  · obtain ⟨j, w630743, -, w030712⟩ := w983981 x₀ h0 e0
    exact ((f.pow l).w506261 y G).symm.trans (w020316 y h _ ((w030712 _).1 fun s i z => by
      rw [v838904.w506261, w630743]; exact (w617143 G a).2 _ i (by rw [Pi.pow_apply, z, zero_pow e1.ne'])))
  have ξ : ∀ s : Fin 2 → W, (E κ s ∘ fun i => aeval (fun k => (X k ^ e : w704041 W 1)) (ι i)) = v749107 ι (s ^ e) :=
    fun s => (w219978 _ s).trans (congrArg _ (funext fun k => by simp))
  refine v037707 (f.pow l) (E κ u) _ h0 (e0.trans (hu ▸ ξ u).symm) (E κ '' {s | ∃ i, s i = 0}) G (fun x' c c' => ?_) y
    fun G' c => w020316 _ h G' fun s i z => ?_
  · obtain ⟨j, w630743, w367541, w030712⟩ := w983981 x' c (c'.trans (hu ▸ ξ u))
    exact ⟨j, w056253 (κ := κ) fun s => (w806794 _ _ _).symm.trans ((w630743 s).trans (ξ s).symm), w367541, Set.forall_mem_image.2 fun s z =>
      (comp_aeval_apply _ _ _).trans (z.elim ((w030712 G).2 (w617143 G a).2 s))⟩
  · obtain ⟨r, rfl⟩ := v485831 e1 s
    rw [← ξ]
    exact (comp_aeval_apply _ _ _).symm.trans (c _ ⟨r, ⟨i, eq_zero_of_pow_eq_zero z⟩, rfl⟩)

theorem pow (I : w763814) : w608803 := fun _ B w821038 _ κ K _ _ _ _ _ _ f d2 _ _ b m ι q φ G => by
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap κ K).injective
  obtain ⟨W, _, _, _, t, ht⟩ : ∃ (W : Type) (_ : Field W) (_ : IsAlgClosed W) (_ : Algebra K W) (t : Fin 2 → W),
      AlgebraicIndependent K t := ⟨AlgebraicClosure (FractionRing (w704041 K 1)), _, inferInstance, inferInstance, _,
    (algebraicIndependent_X _ K).map' (f := IsScalarTower.toAlgHom K (w704041 K 1) _) 
      ((algebraMap (FractionRing (w704041 K 1)) _).injective.comp (IsFractionRing.injective (w704041 K 1) _))⟩
  haveI : CharZero W := charZero_of_injective_algebraMap (algebraMap K W).injective
  letI := ((algebraMap K W).comp (algebraMap κ K)).toAlgebra
  haveI : IsScalarTower κ K W := .of_algebraMap_eq fun _ => rfl
  by_contra h
  obtain ⟨M, ι₀, M0, p, e, w⟩ := v666667 G.w102136 (not_exists.1 h)
  obtain ⟨l, Z, w702372, z0, w617143, w020316⟩ := v044035 I B w821038 d2 p w G.gen ht
  have v : ∀ A ∈ Z, ∀ (s : Fin 2 → K) i, s i = 0 → aeval (v749107 (ι 0) (M *ᵥ s)) A = 0 := fun A a s i z => by
    rw [← e, ← map_eq_zero (algebraMap K W), ← aeval_algebraMap_apply]
    exact (congrArg (aeval · A) (funext fun r => (aeval_algebraMap_apply W s (ι₀ r)).symm)).trans
      ((w617143 A a).2 _ i ((congrArg _ z).trans (map_zero _)))
  obtain ⟨c, hc⟩ := G.one l Z w702372 z0 (fun A a => (w617143 A a).1) w020316 (M *ᵥ ![1, 0]) (M *ᵥ ![0, 1])
    (fun z => one_ne_zero (congrFun (eq_zero_of_mulVec_eq_zero M0 z) 0)) fun A a => ⟨v A a _ 1 rfl, v A a _ 0 rfl⟩
  rw [← mulVec_smul, ← sub_eq_zero, ← mulVec_sub] at hc
  simpa using congrFun (eq_zero_of_mulVec_eq_zero M0 hc) 1

end
end w901613.w101355
