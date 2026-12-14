import P.M40905
import P.M94991
import P.M56808
import P.M40370
import P.M12715
import P.M38827
set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w725121
open Matrix w581521.L w581521.w926680 w581521.w964983.P w581521.w569026.w708367 w810138.w250134 MvPolynomial
open W (w137743 w093127 w039537 v699051 w748115 w921278 w213904 w739545 w467740 w409063 w225675 w997872 v426578 Int v658437 v413262 w134706)
open w964983 (v930430 v376252 w731612)
variable {D : w063846} {Γ : Subgroup (w473129 D.n)} {γ : w473129 D.n} {l t : w427199 D.n ℚ} {y : w295602 D.n ℝ} {B k Y : ℕ} {f g : w295602 D.n ℝ → ℂ}

theorem w484330 : w380327 D Γ 1 k f ↔ f ∈ D.w414667 ∧ ∀ γ ∈ Γ, ∀ y ∈ D.X, f (v089970 γ y) = D.w825404 (v930430 D γ) y ^ k * f y := by
  simp only [w380327, w926680.v974137, w372331, mul_one, one_mul, forall_const]; rfl
theorem v905798 (h : γ ∈ D.w499190 3) : w323984 D.L D.y₀ γ := (((w229411 D 3).1 γ).1 h).1
theorem w174531 (h : γ ∈ D.w499190 3) : D.v463352 D (w277309 γ) := (w229411 D 3).2 γ (v905798 h)
theorem w590317 (γ : w473129 D.n) (y : w295602 D.n ℝ) : w039537 (w277309 γ) y = v089970 γ y := congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem w418333 (γ δ : w473129 D.n) : w277309 (γ * δ) = w277309 γ * w277309 δ := w283727 γ δ
theorem w745033 (γ : w473129 D.n) : w277309 γ * w277309 γ⁻¹ = 1 ∧ w277309 γ⁻¹ * w277309 γ = 1 := w619373 γ
theorem w528135 {a b c : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) (β : Matrix (Fin b) (Fin c) ℚ) (y : w295602 c ℝ) : w039537 (α * β) y = w039537 α (w039537 β y) :=
  (congrArg (· *ᵥ y) (w932100 α β)).trans (mulVec_mulVec y _ _).symm
theorem w003778 (h : γ ∈ D.w499190 3) (m : y ∈ w409063 D (w093127 l)) : v089970 γ y ∈ w409063 D (w093127 (w277309 γ * l * w277309 γ⁻¹)) := ⟨w893910 (v905798 h) m.1, by
  change w039537 _ _ = _
  rw [← w590317, ← w528135, mul_assoc, (w745033 γ).2, mul_one, w528135, show w039537 l y = y from m.2]⟩
theorem w507632 (h : γ ∈ D.w499190 3) (m : w467740 D B y) : w467740 D B (v089970 γ y) := by
  simpa only [one_pow, mul_one, w590317] using w626678 (w174531 h) (w328507 _) ((congrArg (w921278 1) (inv_eq_right_inv (w745033 γ).1)).mpr (w328507 γ⁻¹.1)) m
theorem w930779 (gp : v508713) (w857745 : w260610) (s : v699051 D) (h : γ ∈ D.w499190 3) (m : w925012 D B t l) : w925012 D B t (w277309 γ * l * w277309 γ⁻¹) := by
  obtain ⟨α, ⟨a1, a2, a3⟩, e⟩ := m
  choose A hA using (((w229411 D 3).1 γ).1 h).2
  have := w857745 D _ 1 s (w174531 h) (Nat.coprime_one_left 3) (by
    convert (IsIntegral.of_finite ℤ (of A)).map (Int.castRingHom ℚ).mapMatrix.toIntAlgHom using 1
    ext i j
    have := congrArg (Int.cast : ℤ → ℚ) (hA i j)
    simp only [Matrix.sub_apply, Matrix.one_apply] at this
    push_cast at this
    simp [w277309, Matrix.one_apply, this])
  exact ⟨w277309 γ * α, ⟨w846888 (w174531 h) a1, (congrArg (· ∈ w997872 D) (w932100 (w277309 γ) α)).mpr (((gp D).2.2.1 _ this).2.2 _ a2),
     one_mul B ▸ v481606 (w328507 _) a3⟩, by
    rw [mul_assoc, ← mul_assoc (w277309 γ⁻¹), (w745033 γ).2, one_mul, mul_assoc, e, mul_assoc]⟩
theorem w921753 {B' : ℕ} (m : w925012 D B t l) (h : B ≤ B') : w925012 D B' t l := m.imp fun _ a => ⟨⟨a.1.1, a.1.2.1, w278755 a.1.2.2 h⟩, a.2⟩
def w943397 : Prop := w189009 fun c D X _ t => ∀ Γ Y B, w816164 D Γ Y → ∃ s : Finset (w427199 D.n ℚ), s.card ≤ (X + Y + B + 2) ^ c ∧
  ∀ i l, w925012 D B (t i) l → (w409063 D (w093127 l)).Nonempty ∧ (∃ γ ∈ Γ, w277309 γ * l * w277309 γ⁻¹ ∈ s) ∧ ∀ γ ∈ Γ, w925012 D B (t i) (w277309 γ * l * w277309 γ⁻¹)
theorem w059429 (gp : v508713) (w857745 : w260610) (w361913 : w008321) (w377640 : w335350) (w261767 : w040726) : w943397 := fun D₀ y₀ t₀ C n => by
  classical
  obtain ⟨c₁, _, -, h1⟩ := w261767 D₀ y₀ t₀ C n
  obtain ⟨⟨c₂, h2⟩, c₃, h3⟩ := w377640 n, w361913 n
  obtain ⟨c, hc⟩ : w497977 fun W => (W + (W ^ c₁ + (W + W ^ c₁) ^ c₂)) ^ c₃ := by pb
  refine ⟨c, (), trivial, fun D ι X t s hn b E Γ Y B L => ?_⟩
  obtain ⟨S, s1, s2⟩ := h3 D X hn s b.2.2.2.2.1 Γ Y ((X + B + 2) ^ c₁ + (X + (X + B + 2) ^ c₁ + 2) ^ c₂) L
  have p : (X + B + 2) ^ c₁ ≤ (X + Y + B + 2) ^ c₁ := Nat.pow_le_pow_left (by omega) _
  have p' := Nat.pow_le_pow_left (show X + (X + B + 2) ^ c₁ + 2 ≤ X + Y + B + 2 + (X + Y + B + 2) ^ c₁ by omega) c₂
  refine ⟨S.image (·.1), Finset.card_image_le.trans (s1.trans ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))),
    fun i l m => ?_⟩
  obtain ⟨-, w456816, -, k⟩ := h1 D ι X t s hn b E
  obtain ⟨-, -, w456038, -, k⟩ := k i
  obtain ⟨w674330, -, w399631⟩ := k B l m
  have x : ∃ x, x ∈ w409063 D (w093127 l) := m.elim fun α a => ⟨w039537 α (w039537 ι y₀), a.1.1.2.2.2 _ w456816.1, by
    change w039537 _ _ = _
    rw [← w528135 l, a.2, w528135, w456038]⟩
  obtain ⟨y₁, w223984, y2, -⟩ := h2 D X hn s b.2.2.2.2.1 _ l _ w674330 w399631 x.choose_spec
  obtain ⟨γ, g, q, w087246, w105579, -⟩ := s2 l y₁ w674330 (w278755 w399631 (by omega)) w223984.2 (w526998 y2 (by omega))
  exact ⟨x, ⟨γ, g, Finset.mem_image.2 ⟨q, w087246, by rw [← w105579, mul_assoc, (w745033 γ).1, mul_one]⟩⟩,
    fun γ g => w930779 gp w857745 s (L.1 g) m⟩
theorem w191001 (cn : w731612) (h : γ ∈ D.w499190 3) (m : y ∈ D.X) (e : g (v089970 γ y) = D.w825404 (v930430 D γ) y ^ k * f y) :
    w225675 D k g (v089970 γ y) = w225675 D k f y := by
  rw [w225675, w225675, e, ← (w733844 cn (v905798 h) m).2.2, mul_pow, pow_right_comm, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity),
    norm_mul, norm_pow]
  ring
theorem w403806 (w924829 : F.w311857) (D : w063846) : D.w346320 D.X := (Set.sep_eq_self_iff_mem_true.2 fun _ _ => w889875 : D.v460018 ⊤ D.y₀ = D.X) ▸
  (w924829 D ⊤ _ ⟨w350410, fun _ _ _ _ => trivial, fun _ _ => w889875⟩).2.2.2.2.2.2.2.1
theorem w568974 (s : v699051 D) : ∃ e, v426578 D = e + 1 := Nat.exists_eq_succ_of_ne_zero fun z => s.1 (w128633 D.mem (by
  have := w396689 (D := D) (U := ⊤) ⟨w350410, fun _ _ _ _ => trivial, fun _ _ => w889875⟩
  rw [w063846.w457948, (eq_top_iff.2 fun _ _ => w889875 : w398963 ⊤ = ⊤), top_inf_eq, show Module.finrank ℝ (D.pp D.y₀) / 2 = 0 from z] at this
  exact toLin'.map_eq_zero_iff.1 (LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 this))))
theorem w221502 : v426578 D ≤ D.n := (Nat.div_le_self _ _).trans (rank_le_width _)
theorem w914551 {κ A : Type} (s : A → κ → ℂ) (P : MvPolynomial κ ℂ) (y : A) : aeval (fun i y => s y i) P y = eval (s y) P :=
  comp_aeval_apply _ (Pi.evalAlgHom ℂ (fun _ => ℂ) y) P
theorem w047497 {κ A : Type} (S : Subalgebra ℂ (A → ℂ)) {s : A → κ → ℂ} (h : ∀ i, (s · i) ∈ S) (P : MvPolynomial κ ℂ) :
    (fun y => eval (s y) P) ∈ S := funext (w914551 s P) ▸ eval₂_mem (fun _ _ => S.algebraMap_mem _) h

variable (D Γ)
def v163401 : (w295602 D.n ℝ → ℂ) →ₐ[ℂ] (D.X → ℂ) := Pi.algHom ℂ _ fun y => Pi.evalAlgHom ℂ (fun _ => ℂ) y.1
def w321541 : Subalgebra ℂ (D.X → ℂ) := (w902096 D).map (v163401 D)
def w732858 (k : ℕ) : Submodule ℂ (w321541 D) where
  carrier := {g | ∀ γ ∈ Γ, ∀ y y' : D.X, y'.1 = v089970 γ y → g.1 y' = D.w825404 (v930430 D γ) y ^ k * g.1 y}
  add_mem' a b γ m y y' e := (congrArg₂ (· + ·) (a γ m y y' e) (b γ m y y' e)).trans (mul_add _ _ _).symm
  zero_mem' _ _ _ _ _ := (mul_zero _).symm
  smul_mem' c _ a γ m y y' e := (congrArg (c * ·) (a γ m y y' e)).trans (mul_left_comm _ _ _)
instance : AddCommGroup (w732858 D Γ k) := (w732858 D Γ k).addCommGroup
instance : Module.Free ℂ (w732858 D Γ k) := Module.Free.of_divisionRing ℂ _
variable {D Γ}
def mk (h : w380327 D Γ 1 k f) : w321541 D := ⟨v163401 D f, f, (w484330.1 h).1, rfl⟩
theorem w242872 (h : w380327 D Γ 1 k f) : mk h ∈ w732858 D Γ k := fun γ m y y' e => (congrArg f e).trans ((w484330.1 h).2 γ m y y.2)
theorem w008896 (L : Γ ≤ D.w499190 3) {g : w321541 D} (h : g ∈ w732858 D Γ k) : ∃ (f : _) (s : w380327 D Γ 1 k f), g = mk s := by
  obtain ⟨_, f, m, rfl⟩ := g
  exact ⟨f, w484330.2 ⟨m, fun γ a y b => h γ a ⟨y, b⟩ ⟨_, w893910 (v905798 (L a)) b⟩ rfl⟩, rfl⟩
theorem w268223 {a b : ℕ} {x z : w321541 D} (p : x ∈ w732858 D Γ a) (q : z ∈ w732858 D Γ b) : x * z ∈ w732858 D Γ (a + b) := fun γ m y y' e =>
  (congrArg₂ (· * ·) (p γ m y y' e) (q γ m y y' e)).trans (by rw [pow_add]; exact mul_mul_mul_comm _ _ _ _)
theorem v202846 (i : D.w346320 D.X) : IsDomain (w321541 D) := by
  haveI : Nonempty D.X := ⟨⟨_, w350410⟩⟩
  haveI : NoZeroDivisors (w321541 D) := ⟨by
    rintro ⟨_, f, a, rfl⟩ ⟨_, g, b, rfl⟩ h
    exact (i f g a.1 b.1 fun y m => congrFun (congrArg Subtype.val h) ⟨y, m⟩).imp
      (fun z => Subtype.ext (funext fun y => z y y.2)) fun z => Subtype.ext (funext fun y => z y y.2)⟩
  exact NoZeroDivisors.to_isDomain _
theorem w219665 (L : Γ ≤ D.w499190 3) {N : ℕ} (h : ∀ j (f : Fin j → w295602 D.n ℝ → ℂ), (∀ i, w380327 D Γ 1 k (f i)) →
    LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ≤ N) : Module.Finite ℂ (w732858 D Γ k) ∧ Module.finrank ℂ (w732858 D Γ k) ≤ N := by
  have : Module.rank ℂ (w732858 D Γ k) ≤ N := rank_le fun s i => by
    choose f p q using fun j => w008896 L (s.equivFin.symm j).1.2
    refine h _ f p ?_
    convert (i.comp _ s.equivFin.symm.injective).map' ((w321541 D).val.toLinearMap ∘ₗ (w732858 D Γ k).subtype)
      (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp Subtype.val_injective)) using 1
    exact funext fun j => (congrArg Subtype.val (q j)).symm
  exact ⟨Module.rank_lt_aleph0_iff.1 (this.trans_lt (Cardinal.natCast_lt_aleph0)), Module.finrank_le_of_rank_le this⟩
theorem w569348 (L : Γ ≤ D.w499190 3) {r : ℕ} (b : Module.Basis (Fin r) ℂ (w732858 D Γ k)) : ∃ z : w295602 D.n ℝ → Fin r → ℂ,
    Span D D.X (w380327 D Γ 1 k) z ∧ LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ ∀ i (y : D.X), z y i = (b i).1.1 y := by
  choose f p q using fun j => w008896 L (b j).2
  have e : ∀ i (y : D.X), f i y = (b i).1.1 y := fun i y => (congrFun (congrArg Subtype.val (q i)) y).symm
  refine ⟨fun y i => f i y, ⟨p, fun g m => ⟨b.repr ⟨_, w242872 m⟩, fun y a => ?_⟩⟩, ?_, e⟩
  · have := congrArg (fun x : w732858 D Γ k => x.1.1 ⟨y, a⟩) (b.sum_repr ⟨_, w242872 m⟩)
    simp only [AddSubmonoidClass.coe_finset_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, ← e] at this
    exact this.symm
  · convert b.linearIndependent.map' ((w321541 D).val.toLinearMap ∘ₗ (w732858 D Γ k).subtype)
      (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp Subtype.val_injective)) using 1
    exact funext fun j => funext (e j)
def w473680 (y : D.X) : w321541 D →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ => ℂ) y).comp (w321541 D).val
theorem w908342 {κ : Type} {s : w295602 D.n ℝ → κ → ℂ} (h : ∀ i, w380327 D Γ 1 k (s · i)) (y : D.X) :
    (w473680 y).toRingHom.comp (aeval fun i => mk (h i)).toRingHom = eval (s y) :=
  RingHom.ext fun P => comp_aeval_apply _ (w473680 y) P
theorem w113447 {e w Δ : ℕ} {s : w295602 D.n ℝ → Fin (e + 1) → ℂ} (L : Γ ≤ D.w499190 3) (w579066 : 0 < w) (h : ∀ i, w380327 D Γ 1 w (s · i)) (w674330 : v658437 D.X s)
    (w399631 : ∀ k f, w380327 D Γ 1 (w * k) f → Int D.X Set.univ k f s) (d : ∀ k j (f : Fin j → w295602 D.n ℝ → ℂ), (∀ i, w380327 D Γ 1 k (f i)) →
      LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ≤ Δ * (k + 1) ^ e) : w161820 (w732858 D Γ) (fun i => mk (h i)) w Δ where
  one _ _ _ _ _ := by simp
  mul := w268223
  mem := ⟨w579066, fun i => w242872 (h i)⟩
  ind j P p z := w674330 j P p fun y m => (RingHom.congr_fun (w908342 h ⟨y, m⟩) P).symm.trans ((congrArg (w473680 _) z).trans (map_zero _))
  dim k := w219665 L (d k)
  int k g m := by
    obtain ⟨f, q, rfl⟩ := w008896 L m
    obtain ⟨P, p1, p2, w042049⟩ := w399631 k f q
    exact ⟨P, p1, fun m => (p2 m).1, Subtype.ext (funext fun y => (Polynomial.hom_eval₂ P _ (w473680 y).toRingHom _).trans
      (by rw [w908342]; exact w042049 y y.2))⟩
end w581521.w569026.w725121
