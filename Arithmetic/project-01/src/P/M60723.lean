import P.M45289
import P.M36641

set_option autoImplicit false
noncomputable section
namespace w675311.E.w931733
open MvPolynomial w419881 w419881.w688233 w419881.w351627 w341306.w618655.w935852
section
variable (K : w032377) (P : w813794) {Γ Δ : w632472} {V J : Γ.α → Type} [∀ a, w707904 (V a)] [∀ a, w707904 (J a)]
  {A B : ∀ a, MvPolynomial (V a) ℂ} {G : ∀ a, J a → MvPolynomial (V a) ℂ}

theorem w229018 (h : w309431 Γ A) (e : ∀ a, B a = A a) : w309431 Γ B := (funext e : B = A) ▸ h
theorem w057762 {σ τ : Type} (f : σ → τ) (p : MvPolynomial σ ℂ) : rename f p = aeval (fun i => (X (f i) : MvPolynomial τ ℂ)) p :=
  DFunLike.congr_fun (algHom_ext fun i => by rw [rename_X, aeval_X] : rename f = aeval fun i => (X (f i) : MvPolynomial τ ℂ)) p
include K in
theorem w794211 (h : ∀ Δ σ, v838904 Γ Δ σ → ∀ j : ∀ b, J (σ b), w063846 Δ j → w309431 Δ fun b => G (σ b) (j b)) : w727035 Γ G :=
  h _ _ (v653153 K Γ J) _ (v933449 K Γ J)
include K in
theorem v180813 {σ : Δ.α → Γ.α} (m : v838904 Γ Δ σ) (h : w727035 Γ G) {j : ∀ b, J (σ b)} (hj : w063846 Δ j) : w309431 Δ fun b => G (σ b) (j b) :=
  (w462872 K (((K.mor Γ J).2.2.2.2.2 Δ σ m).2.1 j hj) h :)
variable [∀ a, Fintype (V a)] (t : w568236 Γ V)
include P t
theorem w388578 {i : ∀ a, V a} (h : w063846 Γ i) : w309431 Γ fun a => (X (i a) : MvPolynomial (V a) ℂ) := (P.1 Γ V t).1 i h
theorem w443216 {F : Γ.α → ℂ} (h : w193074 Γ F) : w309431 Γ fun a => (C (F a) : MvPolynomial (V a) ℂ) := (P.1 Γ V t).2.1 F h
theorem w582676 (h : w309431 Γ A) (h' : w309431 Γ B) : w309431 Γ fun a => A a + B a := ((P.1 Γ V t).2.2.1 A B h h').1
variable [∀ a, Fintype (J a)] (t' : w568236 Γ J)
include t'
theorem w752326 (h : w727035 Γ G) : w309431 Γ fun a => ∑ j, G a j := ((P.1 Γ V t).2.2.2.2 J G t' h).1
theorem w516608 (h : w727035 Γ G) {f : ∀ a, MvPolynomial (J a) ℂ} (hf : w309431 Γ f) : w309431 Γ fun a => aeval (G a) (f a) :=
  ((P.1 Γ V t).2.2.2.2 J G t' h).2.2.1 f hf
end

variable (K : w032377) (P : w813794) {Γ : w632472} {s N : Γ.α → ℕ} (hs : w417231 Γ s) (hN : w417231 Γ N)
include K hs hN
theorem w328124 : w568236 Γ fun a => v973332 (s a) (N a) := w917920 K (w616670 K (w317951 K hs (w220534 1))) (w616670 K hN)
include P

theorem w435162 {G : ∀ a, Fin (s a + 1) → v288669 (N a) ℂ} (hG : w727035 Γ G) : w309431 Γ fun a => w258717 (G a) :=
  (P.1 Γ _ (w328124 K hs hN)).2.2.2.1 (fun a => s a + 1) (fun a u => rename (fun i => (u.2, i)) (G a u.1)) (w317951 K hs (w220534 1))
    (w794211 K fun Δ σ m u hu => w229018 (w516608 P (w864074 K m (w328124 K hs hN)) (w864074 K m (w616670 K hN)) (G := fun b i => X ((u b).2, i))
      (w794211 K fun _ _ m' _ hi => w388578 P (w864074 K (v879687 K m m') (w328124 K hs hN)) (w237790 K (w184345 K m' (w714907 K hu).2) hi))
      (v180813 K m hG (w714907 K hu).1)) fun _ => w057762 _ _)

attribute [local irreducible] w393319 w547636 w238639 w309431 w193074 w418122 w063846 w568236
variable {F : ∀ a, w572068 (s a) (N a) ℂ} (hF : w309431 Γ F)
include hF

theorem w261143 {z : ∀ a, v973332 (s a) (N a) → ℂ} (hz : w295602 Γ z) : w309431 Γ fun a => w238639 (F a) (z a) := by
  refine w229018 (w516608 P (w616670 K hN) (w328124 K hs hN) (G := fun a q => if q.1 = 0 then X q.2 else C (z a q)) (w794211 K fun Δ σ m q hq => ?_) hF)
    fun a => by rw [w238639]
  have c : w418122 Δ fun b => (q b).1 = 0 := v694194 (w968726 K (w506766 K (w714907 K hq).1) (w220534 0)) fun b => by
    rw [Nat.le_zero, Fin.ext_iff]
    rfl
  have t := w864074 K m (w616670 K hN)
  refine w229018 (w582676 P t (w153602 K (w443216 P t ((K.w780666.1 Δ _ _ (v379739 K Δ) (v356603 K Δ)).2.2.2.2.2 _ c)) (w388578 P t (w714907 K hq).2))
    (w443216 P t ((K.w780666.1 Δ _ _ (v356603 K Δ) (w191004 K m hz hq)).2.2.2.2.2 _ c))) fun b => ?_
  split_ifs <;> simp

variable {g : ∀ a, Matrix (Fin (N a)) (Fin (N a)) ℂ} (hg : w295602 Γ fun a (u : Fin (N a) × Fin (N a)) => g a u.1 u.2)
include hg

theorem w738478 : w309431 Γ fun a => w547636 (g a) (F a) := by
  refine w229018 (w516608 P (w328124 K hs hN) (w328124 K hs hN) (G := fun a q => ∑ j, C (g a q.2 j) * X (q.1, j)) (w794211 K fun Δ σ m q hq => ?_) hF)
    fun a => by rw [w547636]
  refine w752326 P (w864074 K m (w328124 K hs hN)) (w864074 K m (w616670 K hN)) (G := fun b j => C (g (σ b) (q b).2 j) * X ((q b).1, j))
    (w794211 K fun Θ τ m' j hj => ?_)
  have t := w864074 K (v879687 K m m') (w328124 K hs hN)
  have a := w443216 P t (w191004 K (v879687 K m m') hg (w237790 K (w184345 K m' (w714907 K hq).2) hj))
  have b := w388578 P t (w237790 K (w184345 K m' (w714907 K hq).1) hj)
  exact w153602 K a b

theorem w846682 : w309431 Γ fun a => w393319 (g a) (F a) := by
  refine w229018 (w752326 P (w328124 K hs hN) (w917920 K (w328124 K hs hN) (w616670 K hN))
    (G := fun a u => C (g a u.1.2 u.2) * (X (u.1.1, u.2) * pderiv u.1 (F a))) (w794211 K fun Δ σ m u hu => ?_)) fun a => ?_
  · have t := w864074 K m (w328124 K hs hN)
    have h1 := (w714907 K hu).1
    have a := w443216 P t (w191004 K m hg (w237790 K (w714907 K h1).2 (w714907 K hu).2))
    have b := w388578 P t (w237790 K (w714907 K h1).1 (w714907 K hu).2)
    have c := w590837 K t (w462872 K m hF) h1
    exact w153602 K a (w153602 K b c)
  · simp only [w393319, Fintype.sum_prod_type]

omit hg in
theorem inj : w418122 Γ fun a => ∀ Y, w393319 Y (F a) = 0 → Y = 0 := by
  have t := w917920 K (w616670 K hN) (w616670 K hN)
  refine v694194 (w691979 K t (Φ := fun a y => (∀ x, eval x (w393319 (Matrix.of fun i j => y (i, j)) (F a)) = 0) → ∀ u, y u = 0)
    fun Δ σ m y hy => v825352 K ?_ ?_) fun a => ⟨fun h y e u => ?_, fun h Y e => ?_⟩
  · have q := w846682 K P (w408590 K m hs) (w408590 K m hN) (F := fun b => F (σ b)) (w462872 K m hF) (g := fun b => Matrix.of fun i j => y b (i, j)) hy
    refine w691979 K (w864074 K m (w328124 K hs hN)) (Φ := fun b x => eval x (w393319 (Matrix.of fun i j => y b (i, j)) (F (σ b))) = 0)
      fun Θ τ m' x hx => ?_
    exact eq K (w130823 K (w864074 K (v879687 K m m') (w328124 K hs hN)) (w462872 K m' q) hx) (v356603 K Θ)
  · exact w465623 K (w864074 K m t) (Φ := fun b u => y b u = 0) fun Θ τ m' u hu => eq K (w191004 K m' hy hu) (v356603 K Θ)
  · exact congrFun (congrFun (h _ (MvPolynomial.funext fun x => (e x).trans (map_zero _).symm)) u.1) u.2
  · exact Matrix.ext fun i j => h (fun u => Y u.1 u.2) (fun x => (congrArg (eval x) e).trans (map_zero _)) (i, j)
end w675311.E.w931733

namespace w675311.E
theorem w305190 : w806945 → w813794 → w073375 := fun f P _ _ _ hs hN =>
  ⟨fun _ h => w931733.w435162 f.tow032377 P hs hN h, fun _ h => ⟨fun _ g => ⟨w931733.w738478 f.tow032377 P hs hN h g, w931733.w846682 f.tow032377 P hs hN h g⟩,
    fun _ z => w931733.w261143 f.tow032377 P hs hN h z, w931733.inj f.tow032377 P hs hN h⟩⟩
end w675311.E
