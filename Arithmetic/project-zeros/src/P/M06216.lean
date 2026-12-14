module

public import P.M80787

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961.w883257
open v747052
universe u
variable {R : Type} [CommRing R] {M N : v747052.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ]
  [Fintype μ]

def w127666 (Γ : M.Sub (Unit ⊕ Unit)) (f : M.W →ₗ[R] M.W) : Prop :=
  ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f (x (.inl ()))

theorem w127666.v442004 {Γ Δ : M.Sub (Unit ⊕ Unit)} {f} (h : w127666 Γ f) (h' : w127666 Δ f) :
    Γ = Δ :=
  Sub.ext fun x => (h x).trans (h' x).symm

theorem w127666.v048687 {Γ : M.Sub (Unit ⊕ Unit)} {f g} (h : w127666 Γ f) (h' : w127666 Γ g) :
    f = g :=
  LinearMap.ext fun w => (h' (Sum.elim (fun _ => w) fun _ => f w)).1 ((h _).2 rfl)

theorem w127666.v333875 {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : w127666 Γ f) :
    Γ.map (w996693 R Sum.inl) = ⊤ :=
  Sub.ext fun x => iff_of_true
    (Sub.w708436.2 ⟨Sum.elim x fun _ => f (x ()), (h _).2 rfl, rfl⟩) (by simp)

theorem w127666.v565515 {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : w127666 Γ f) :
    Γ ⊓ Sub.v663963 (w996693 R Sum.inl) ⊥ = ⊥ := by
  refine Sub.ext fun x => ?_
  simp only [Sub.v105341, Submodule.mem_inf, Sub.w336600, Sub.v254729, Submodule.mem_bot,
    h x]
  refine ⟨fun ⟨h1, h0⟩ => funext fun u => ?_, fun hx => by simp [hx]⟩
  have : x (.inl ()) = 0 := congrFun h0 ()
  rcases u with ⟨⟩ | ⟨⟩ <;> simp [h1, this]

theorem w981084 {Γ : M.Sub (Unit ⊕ Unit)} (total : Γ.map (w996693 R Sum.inl) = ⊤)
    (single : Γ ⊓ Sub.v663963 (w996693 R Sum.inl) ⊥ = ⊥) : ∃ f, w127666 Γ f := by
  let π : Γ.1 →ₗ[R] M.W := (LinearMap.proj (.inl ())).comp Γ.1.subtype
  have inj : Function.Injective π := by
    refine (injective_iff_map_eq_zero π).2 fun x hx => Subtype.ext ?_
    have : (x : Unit ⊕ Unit → M.W) ∈ (Γ ⊓ Sub.v663963 (w996693 R Sum.inl) ⊥).1 := by
      simp [funext_iff]
      exact fun _ => hx
    simpa [single] using this
  have surj : Function.Surjective π := fun w => by
    obtain ⟨x, hx, hxw⟩ :=
      Sub.w708436.1 (by simp [total] : (fun _ => w) ∈ (Γ.map (w996693 R Sum.inl)).1)
    exact ⟨⟨x, hx⟩, congrFun hxw ()⟩
  let e := LinearEquiv.ofBijective π ⟨inj, surj⟩
  refine ⟨(LinearMap.proj (.inr ())).comp (Γ.1.subtype.comp e.symm.toLinearMap),
    fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have he : e.symm (x (.inl ())) = ⟨x, hx⟩ := e.symm_apply_eq.2 rfl
    simp [he]
  · convert (e.symm (x (.inl ()))).2 using 1
    ext (⟨⟩ | ⟨⟩)
    exacts [(e.apply_symm_apply _).symm, hx]

theorem w127666.v987712 {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : w127666 Γ f) (φ : M.Hom N) :
    ∃ g, w127666 (φ.app _ Γ) g := by
  refine w981084 ?_ ?_
  · rw [← φ.w169061, h.v333875, Hom.w922136]
  · rw [show (⊥ : N.Sub Unit) = φ.app Unit ⊥ from (Hom.w696044 φ).symm, ← φ.w884161,
      ← Hom.w102243, h.v565515, Hom.w696044]

def v908891 (Γ : M.Sub (Unit ⊕ Unit)) (a b : μ) : M.Sub μ :=
  Γ.v663963 (w996693 R (Sum.elim (fun _ => a) fun _ => b))

theorem w127666.v915406 {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : w127666 Γ f) {a b : μ} {x} :
    x ∈ (v908891 Γ a b).1 ↔ x b = f (x a) := by
  unfold v908891
  exact Sub.w336600.trans (h _)

theorem w562506 (φ : M.Hom N) (Γ : M.Sub (Unit ⊕ Unit)) (a b : μ) :
    φ.app μ (v908891 Γ a b) = v908891 (φ.app _ Γ) a b :=
  φ.w884161 _ _

def w501406 (M : v747052.{u} R) (r : R) : M.Sub (Unit ⊕ Unit) :=
  Sub.v663963 (w996693 R Sum.inr - r • w996693 R Sum.inl) (⊥ : M.Sub Unit)

theorem w874504 (r : R) : w127666 (w501406 M r) (algebraMap R (Module.End R M.W) r) := by
  intro x
  rw [w501406, Sub.v205885, Sub.v254729, Submodule.mem_bot, w234840, w744018, w491894,
    w491894, sub_eq_zero, funext_iff, Module.algebraMap_end_apply]
  exact ⟨fun h => h (), fun h u => by cases u; exact h⟩

theorem w974954 (φ : M.Hom N) (r : R) : φ.app _ (w501406 M r) = w501406 N r := by
  unfold w501406
  rw [φ.w884161, Hom.w696044]

def w392234 (Γ Δ : M.Sub (Unit ⊕ Unit)) : M.Sub (Unit ⊕ Unit) :=
  (v908891 Δ (0 : Fin 3) 1 ⊓ v908891 Γ 1 2).map (w996693 R (Sum.elim (fun _ => 0) fun _ => 2))

theorem w127666.mul {Γ Δ : M.Sub (Unit ⊕ Unit)} {f g : Module.End R M.W} (hf : w127666 Γ f)
    (hg : w127666 Δ g) : w127666 (w392234 Γ Δ) (f * g) := by
  intro x
  simp only [w392234, Sub.w708436, Sub.v105341, Submodule.mem_inf, hg.v915406, hf.v915406]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    simp [h1, h2]
  · refine fun hx => ⟨![x (.inl ()), g (x (.inl ())), x (.inr ())], by simp [hx], ?_⟩
    ext (⟨⟩ | ⟨⟩) <;> simp

theorem w906875 (φ : M.Hom N) (Γ Δ : M.Sub (Unit ⊕ Unit)) :
    φ.app _ (w392234 Γ Δ) = w392234 (φ.app _ Γ) (φ.app _ Δ) := by
  unfold w392234
  rw [φ.w169061, Hom.w102243, w562506, w562506]

def w687144 (Γ Δ : M.Sub (Unit ⊕ Unit)) : M.Sub (Unit ⊕ Unit) :=
  (v908891 Γ (0 : Fin 3) 1 ⊓ v908891 Δ 0 2).map
    (Matrix.fromRows (w996693 R fun _ => 0) (w996693 R (fun _ => 1) + w996693 R fun _ => 2))

theorem w127666.add {Γ Δ : M.Sub (Unit ⊕ Unit)} {f g : Module.End R M.W} (hf : w127666 Γ f)
    (hg : w127666 Δ g) : w127666 (w687144 Γ Δ) (f + g) := by
  intro x
  simp only [w687144, Sub.v501117, Sub.v105341, Submodule.mem_inf, hf.v915406, hg.v915406]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    simp [w668979, w228837, h1, h2]
  · refine fun hx => ⟨![x (.inl ()), f (x (.inl ())), g (x (.inl ()))], by simp, ?_⟩
    ext (⟨⟩ | ⟨⟩) <;> simp [w668979, w228837, hx]

theorem w904733 (φ : M.Hom N) (Γ Δ : M.Sub (Unit ⊕ Unit)) :
    φ.app _ (w687144 Γ Δ) = w687144 (φ.app _ Γ) (φ.app _ Δ) := by
  unfold w687144
  rw [φ.w169061, Hom.w102243, w562506, w562506]

def w835111 (G : M.Sub (ι ⊕ κ)) (A : M.Sub ι) : M.Sub κ :=
  (G ⊓ A.v663963 (w996693 R Sum.inl)).map (w996693 R Sum.inr)
def w801108 (G : M.Sub (ι ⊕ κ)) (B : M.Sub κ) : M.Sub ι :=
  (G ⊓ B.v663963 (w996693 R Sum.inr)).map (w996693 R Sum.inl)

section
variable {G : M.Sub (ι ⊕ κ)} {F : (ι → M.W) →ₗ[R] (κ → M.W)}
  (hG : ∀ x, x ∈ G.1 ↔ (fun k => x (.inr k)) = F fun i => x (.inl i))
include hG

theorem w238030 (A : M.Sub ι) : (w835111 G A).1 = A.1.map F := by
  ext y
  simp only [w835111, Sub.w708436, Submodule.mem_map, Sub.v105341, Submodule.mem_inf,
    Sub.w336600]
  constructor
  · rintro ⟨x, ⟨hx, hA⟩, rfl⟩
    exact ⟨_, hA, ((hG x).1 hx).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨Sum.elim a (F a), ⟨(hG _).2 rfl, ha⟩, rfl⟩

theorem w275222 (B : M.Sub κ) : (w801108 G B).1 = B.1.comap F := by
  ext x
  simp only [w801108, Sub.w708436, Submodule.mem_comap, Sub.v105341, Submodule.mem_inf,
    Sub.w336600]
  constructor
  · rintro ⟨z, ⟨hz, hB⟩, rfl⟩
    exact (hG z).1 hz ▸ hB
  · exact fun hx => ⟨Sum.elim x (F x), ⟨(hG _).2 rfl, hx⟩, rfl⟩
end

theorem w896240 (φ : M.Hom N) (G : M.Sub (ι ⊕ κ)) (A : M.Sub ι) :
    φ.app κ (w835111 G A) = w835111 (φ.app _ G) (φ.app ι A) := by
  unfold w835111
  rw [φ.w169061, Hom.w102243, φ.w884161]

theorem w629205 (φ : M.Hom N) (G : M.Sub (ι ⊕ κ)) (B : M.Sub κ) :
    φ.app ι (w801108 G B) = w801108 (φ.app _ G) (φ.app κ B) := by
  unfold w801108
  rw [φ.w169061, Hom.w102243, φ.w884161]

def w556059 (ι : Type) [Fintype ι] (Γ : M.Sub (Unit ⊕ Unit)) : M.Sub (ι ⊕ ι) :=
  Finset.univ.inf fun i => v908891 Γ (.inl i) (.inr i)

theorem w127666.w911266 {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : w127666 Γ f) (x) :
    x ∈ (w556059 ι Γ).1 ↔ (fun i => x (.inr i)) = f.compLeft ι fun i => x (.inl i) := by
  rw [w556059, Sub.w257107, Submodule.mem_finsetInf, funext_iff]
  simp only [Finset.mem_univ, true_implies, h.v915406]
  rfl

theorem w256041 (φ : M.Hom N) (Γ : M.Sub (Unit ⊕ Unit)) :
    φ.app _ (w556059 ι Γ) = w556059 ι (φ.app _ Γ) := by
  unfold w556059
  rw [Hom.w801567]
  simp only [w562506]

def w434079 (Γ : κ → ι → M.Sub (Unit ⊕ Unit)) : M.Sub (ι ⊕ κ) :=
  (Finset.univ.inf fun p : κ × ι => v908891 (Γ p.1 p.2) (Sum.inl p.2 : ι ⊕ κ × ι) (.inr p)).map
    (Matrix.fromRows (w996693 R Sum.inl) (Matrix.fromCols 0 (w996693 R Prod.fst).transpose))

private theorem w613244 (w : κ × ι → M.W) (k : κ) :
    v089970 M.W (w996693 R (Prod.fst : κ × ι → κ)).transpose w k = ∑ i, w (k, i) := by
  classical
  simp [w830422, Fintype.sum_prod_type_right, Matrix.transpose_apply, w996693]

theorem w947683 {Γ : κ → ι → M.Sub (Unit ⊕ Unit)} {f : κ → ι → M.W →ₗ[R] M.W}
    (h : ∀ k i, w127666 (Γ k i) (f k i)) (x) :
    x ∈ (w434079 Γ).1 ↔ ∀ k, x (.inr k) = ∑ i, f k i (x (.inl i)) := by
  have hmem : ∀ z : ι ⊕ κ × ι → M.W, z ∈ (Finset.univ.inf fun p : κ × ι =>
      v908891 (Γ p.1 p.2) (Sum.inl p.2 : ι ⊕ κ × ι) (.inr p)).1 ↔
      ∀ p : κ × ι, z (.inr p) = f p.1 p.2 (z (.inl p.2)) := by
    intro z
    simp only [Sub.w257107, Submodule.mem_finsetInf, Finset.mem_univ, true_implies]
    exact forall_congr' fun p => (h p.1 p.2).v915406
  have hact : ∀ z : ι ⊕ κ × ι → M.W, v089970 M.W (Matrix.fromRows (w996693 R Sum.inl)
      (Matrix.fromCols 0 (w996693 R Prod.fst).transpose)) z =
      Sum.elim (fun i => z (.inl i)) fun k => ∑ i, z (.inr (k, i)) := by
    intro z
    rw [w668979, w015096, w491894, w237600, zero_add]
    congr 1
    funext k
    exact w613244 _ k
  rw [w434079, Sub.v501117]
  simp only [hmem, hact]
  constructor
  · rintro ⟨z, hz, rfl⟩ k
    simp [hz]
  · intro hx
    refine ⟨Sum.elim (fun i => x (.inl i)) fun p => f p.1 p.2 (x (.inl p.2)), fun p => rfl, ?_⟩
    ext (i | k)
    · rfl
    · simp [hx k]

theorem w381583 {A B : M.Sub Unit} (h : IsCompl A B) :
    ∃ (Γ : M.Sub (Unit ⊕ Unit)) (e : M.W →ₗ[R] M.W),
    w127666 Γ e ∧ ∀ w v, v = e w ↔ (fun _ => v) ∈ A.1 ∧ (fun _ => w - v) ∈ B.1 := by
  let Γ : M.Sub (Unit ⊕ Unit) :=
    A.v663963 (w996693 R Sum.inr) ⊓ B.v663963 (w996693 R Sum.inl - w996693 R Sum.inr)
  have mem : ∀ x, x ∈ Γ.1 ↔ x ∘ Sum.inr ∈ A.1 ∧ x ∘ Sum.inl - x ∘ Sum.inr ∈ B.1 := fun x => by
    simp only [Γ, Sub.v105341, Submodule.mem_inf, Sub.v205885, w234840, w491894]
  have hinf : A.1 ⊓ B.1 = ⊥ := by rw [← Sub.v105341, h.inf_eq_bot, Sub.v254729]
  have hsup : A.1 ⊔ B.1 = ⊤ := by rw [← Sub.v836936, h.sup_eq_top, Sub.v909321]
  have total : Γ.map (w996693 R Sum.inl) = ⊤ := by
    refine Sub.ext fun w => iff_of_true ?_ (by simp)
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hsup ▸ Submodule.mem_top : w ∈ A.1 ⊔ B.1)
    exact Sub.w708436.2 ⟨Sum.elim (a + b) a, (mem _).2 ⟨ha, by simpa using hb⟩, rfl⟩
  have single : Γ ⊓ Sub.v663963 (w996693 R Sum.inl) ⊥ = ⊥ := by
    refine Sub.ext fun x => ?_
    simp only [Sub.v105341, Submodule.mem_inf, Sub.w336600, mem, Sub.v254729,
      Submodule.mem_bot]
    refine ⟨fun ⟨⟨ha, hb⟩, h0⟩ => ?_, fun hx => by simp [hx]⟩
    rw [h0, zero_sub, neg_mem_iff] at hb
    have h2 : x ∘ Sum.inr ∈ A.1 ⊓ B.1 := ⟨ha, hb⟩
    rw [hinf, Submodule.mem_bot] at h2
    ext (⟨⟩ | ⟨⟩)
    exacts [congrFun h0 (), congrFun h2 ()]
  obtain ⟨e, he⟩ := w981084 total single
  exact ⟨Γ, e, he, fun w v => (he (Sum.elim (fun _ => w) fun _ => v)).symm.trans (mem _)⟩

end w357961.w883257
