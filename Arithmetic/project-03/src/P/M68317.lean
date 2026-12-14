import P.M15994

open w123946 w892023 w357067.w664428 Matrix Module
noncomputable section
namespace w439130.w611278.Dual
namespace w658287

variable {m : ℕ}

theorem w699486 (τ : Matrix (Fin m) (Fin m) ℂ) (a : w811617 (Fin m)) :
    w242173.K.w443008 τ (v382633 a) = τ *ᵥ (fun i => (a.1 i : ℂ)) + fun i => (a.2 i : ℂ) := by
  show τ *ᵥ (fun i => ((a.1 i : ℝ) : ℂ)) + (fun i => ((a.2 i : ℝ) : ℂ)) = _
  simp only [Complex.ofReal_ratCast]

def w928944 (τ : Matrix (Fin m) (Fin m) ℂ) : w811617 (Fin m) →+ (Fin m → ℂ) :=
  AddMonoidHom.mk' (fun a => w242173.K.w443008 τ (v382633 a)) fun a b => by
    have h : ∀ u v : Fin m → ℚ, (fun i => ((u + v) i : ℂ)) = (fun i => (u i : ℂ)) + fun i => (v i : ℂ) :=
      fun u v => funext fun i => by simp
    rw [w699486, w699486, w699486, Prod.fst_add, Prod.snd_add, h, h, mulVec_add]
    abel

theorem w027082 (τ : Matrix (Fin m) (Fin m) ℂ) (a : w811617 (Fin m)) :
    w928944 τ a = w242173.K.w443008 τ (v382633 a) := rfl

theorem w774180 (τ : Matrix (Fin m) (Fin m) ℂ) (q : Fin m ⊕ Fin m → ℚ) :
    Dual.w443008 τ q = w928944 τ (q ∘ Sum.inl, q ∘ Sum.inr) := by
  rw [w027082, w699486]
  ext i
  simp [Dual.w443008, fromCols_mulVec, Function.comp_def]

theorem w454965 (τ : Matrix (Fin m) (Fin m) ℂ) (b : w811617 (Fin m)) :
    Dual.w443008 τ (Sum.elim b.1 b.2) = w928944 τ b := by
  rw [w774180, Sum.elim_comp_inl, Sum.elim_comp_inr]

theorem w878565 (l q : Fin m ⊕ Fin m → ℚ) :
    v137121 l q = w419095 (l ∘ Sum.inl, l ∘ Sum.inr) (q ∘ Sum.inl, q ∘ Sum.inr) := by
  simp [v137121, w419095, dotProduct, Finset.sum_sub_distrib]

theorem w557802 (a b : w811617 (Fin m)) : w419095 a b = -w419095 b a := by
  unfold w419095
  rw [dotProduct_comm a.1, dotProduct_comm a.2]
  ring

theorem w251177 {τ : Matrix (Fin m) (Fin m) ℂ} {b : w811617 (Fin m)} (h : b ∈ w123946.w829584 _) :
    w836993 τ 1 (w928944 τ b) := by
  obtain ⟨h₁, h₂⟩ := AddSubgroup.mem_prod.1 h
  choose k₁ e₁ using fun i => AddSubgroup.mem_zmultiples_iff.1 ((AddSubgroup.mem_pi _).1 h₁ i trivial)
  choose k₂ e₂ using fun i => AddSubgroup.mem_zmultiples_iff.1 ((AddSubgroup.mem_pi _).1 h₂ i trivial)
  refine ⟨Sum.elim k₁ k₂, ?_⟩
  rw [w774180]
  congr 1
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp [← e₁ i]
  · simp [← e₂ i]

theorem w996638 {τ : Matrix (Fin m) (Fin m) ℂ} {z : Fin m → ℂ} (h : w836993 τ 1 z) :
    ∃ b ∈ w123946.w829584 (Fin m), z = w928944 τ b := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨(fun i => (k (.inl i) : ℚ), fun i => (k (.inr i) : ℚ)),
    AddSubgroup.mem_prod.2 ⟨(AddSubgroup.mem_pi _).2 fun i _ => AddSubgroup.mem_zmultiples_iff.2
      ⟨k (.inl i), by simp⟩, (AddSubgroup.mem_pi _).2 fun i _ => AddSubgroup.mem_zmultiples_iff.2
      ⟨k (.inr i), by simp⟩⟩, ?_⟩
  rw [w774180]
  congr 1
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp

def w381272 {E : Type} [AddCommGroup E] (a : Matrix (Fin 4) (Fin 4) ℤ) (x : Fin 8 → E) :
    Bool × Fin 4 → E := fun p =>
  cond p.1 (x (p.2.castAdd 4)) (x (p.2.natAdd 4) - ∑ j, a p.2 j • x (j.castAdd 4))

theorem w990622 {E F : Type} [AddCommGroup E] [AddCommGroup F] (f : E →+ F)
    (a : Matrix (Fin 4) (Fin 4) ℤ) (x : Fin 8 → E) (p : Bool × Fin 4) :
    f (w381272 a x p) = w381272 a (fun k => f (x k)) p := by
  obtain ⟨_ | _, i⟩ := p <;> simp [w381272, map_sub, map_sum, map_zsmul]

theorem w374353 {E : Type} [AddCommGroup E] (a : Matrix (Fin 4) (Fin 4) ℤ)
    (y : Bool × Fin 4 → E) : w381272 a (Fin.addCases (m := 4) (n := 4) (fun i => y (true, i))
      fun i => y (false, i) + ∑ j, a i j • y (true, j)) = y := by
  refine funext fun p => ?_
  obtain ⟨_ | _, i⟩ := p <;>
    simp only [w381272, cond_true, cond_false, Fin.addCases_left, Fin.addCases_right, add_sub_cancel_right]

end w658287

open w658287 in
theorem w307392 : w658287 := by
  intro g l Ω W L φ Λ w247176 _ iso w069986 ⟨a, sh⟩ hΛ hL
  choose N hN using fun k => iso.lin k
  let Ψ : (Fin (8 * g) → ℂ) →ₗ[ℂ] Bool × Fin 4 → Fin g → ℂ :=
    LinearMap.pi fun p => cond p.1 (N (p.2.castAdd 4)).mulVecLin
      ((N (p.2.natAdd 4)).mulVecLin - ∑ j, (a p.2 j : ℂ) • (N (j.castAdd 4)).mulVecLin)
  have w877703 : ∀ w, Ψ w = w381272 a fun k => N k *ᵥ w := fun w => by
    refine funext fun p => ?_
    obtain ⟨_ | _, i⟩ := p <;> simp [Ψ, w381272, LinearMap.sum_apply, Int.cast_smul_eq_zsmul]
  have hΨ : ∀ b, Ψ (w928944 W b) = fun p => w928944 Ω (w381272 a (fun k => φ k b) p) := fun b => by
    refine funext fun p => ?_
    rw [w877703, w990622]
    exact congrArg (fun x => w381272 a x p) (funext fun k => (hN k b).symm)
  have w571671 : ∀ y : Bool × Fin 4 → w811617 (Fin g), ∃ b, w381272 a (fun k => φ k b) = y := fun y => by
    obtain ⟨b, hb⟩ := w069986 (Fin.addCases (m := 4) (n := 4) (fun i => y (true, i))
      fun i => y (false, i) + ∑ j, a i j • y (true, j))
    exact ⟨b, (congrArg (w381272 a) (funext hb)).trans (w374353 a y)⟩
  obtain ⟨P, hP⟩ := w242173.K.w421579.w867373 w247176
  have dense : DenseRange fun y : Bool × Fin 4 → w811617 (Fin g) => fun p => w928944 Ω (y p) := by
    have hd : DenseRange (w928944 Ω) := by
      have : ⇑(w928944 Ω) = P ∘ v382633 := funext fun b => (congrFun hP (v382633 b)).symm
      rw [this]
      exact P.surjective.denseRange.comp w983094 P.continuous
    exact DenseRange.piMap (ι := Bool × Fin 4) fun _ => hd
  have w020667 : Function.Surjective Ψ := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    intro z _
    refine closure_minimal ?_ (LinearMap.range Ψ).closed_of_finiteDimensional (dense z)
    rintro _ ⟨y, rfl⟩
    obtain ⟨b, rfl⟩ := w571671 y
    exact LinearMap.mem_range.2 ⟨_, hΨ b⟩
  have inj : Function.Injective Ψ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_pi_fintype]; try ring)).2 w020667
  let e := LinearEquiv.ofBijective Ψ ⟨inj, w020667⟩
  have he : ∀ w, e w = Ψ w := fun _ => rfl
  let T := e.symm
  have hT : ∀ z, Ψ (T z) = z := fun z => by
    rw [← he]
    exact e.apply_symm_apply z
  have hT' : ∀ w, T (Ψ w) = w := fun w => by
    rw [← he]
    exact e.symm_apply_apply w
  have w967415 : ∀ b ∈ L, w928944 Ω b ∈ Λ := fun b h => by
    rw [← w454965]
    exact (hL b).2 h
  have w485133 : ∀ z ∈ Λ, ∃ r ∈ L, z = w928944 Ω r := fun z h => by
    obtain ⟨r, -, rfl⟩ := w996638 (hΛ z h)
    refine ⟨r, (hL r).1 ?_, rfl⟩
    rw [w454965]
    exact h
  have dual : ∀ c, w015127 L c → w101243 Ω Λ (w928944 Ω c) := fun c h => by
    refine ⟨Sum.elim c.1 c.2, (w454965 Ω c).symm, fun l o => ?_⟩
    have mem : (l ∘ Sum.inl, l ∘ Sum.inr) ∈ L := (hL _).1 (by
      show Dual.w443008 Ω (Sum.elim (l ∘ Sum.inl) (l ∘ Sum.inr)) ∈ Λ
      rwa [Sum.elim_comp_inl_inr])
    obtain ⟨k, hk⟩ := h _ mem
    refine ⟨-k, ?_⟩
    rw [w878565, Sum.elim_comp_inl, Sum.elim_comp_inr, w557802, Prod.mk.eta, hk, Int.cast_neg]
  have du : ∀ q, (∀ l, Dual.w443008 Ω l ∈ Λ → ∃ k : ℤ, v137121 l q = k) →
      w015127 L (q ∘ Sum.inl, q ∘ Sum.inr) := fun q h => by
    intro b mem
    obtain ⟨k, hk⟩ := h (Sum.elim b.1 b.2) ((hL b).2 mem)
    rw [w878565, Sum.elim_comp_inl, Sum.elim_comp_inr, Prod.mk.eta] at hk
    exact ⟨-k, by rw [w557802, hk, Int.cast_neg]⟩
  refine ⟨T, fun z => ⟨fun hz j => ?_, fun hz => ?_⟩⟩
  · obtain ⟨b, hb, e⟩ := w996638 hz
    have s := (sh b).1 hb j
    have hz' : z = Ψ (w928944 W b) := by rw [← e, hT]
    rw [hz', hΨ]
    exact ⟨w967415 _ s.2, dual _ s.1⟩
  · choose r hr w485201 using fun j => w485133 _ (hz j).1
    have hd : ∀ j, ∃ q, z (true, j) = Dual.w443008 Ω q ∧
        ∀ l, Dual.w443008 Ω l ∈ Λ → ∃ k : ℤ, v137121 l q = k := fun j => (hz j).2
    choose q eq' hq using hd
    obtain ⟨b, hb⟩ := w571671 fun p => cond p.1 (q p.2 ∘ Sum.inl, q p.2 ∘ Sum.inr) (r p.2)
    have e : T z = w928944 W b := by
      have : z = Ψ (w928944 W b) := by
        rw [hΨ, hb]
        refine funext fun p => ?_
        obtain ⟨_ | _, j⟩ := p
        · exact w485201 j
        · exact (eq' j).trans (w774180 Ω (q j))
      rw [this, hT']
    rw [e]
    refine w251177 ((sh b).2 fun j => ?_)
    have h₁ := congrFun hb (true, j)
    have h₂ := congrFun hb (false, j)
    simp only [w381272, cond_true, cond_false] at h₁ h₂
    rw [h₁, h₂]
    exact ⟨du _ (hq j), hr j⟩

end w439130.w611278.Dual
