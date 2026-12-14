module

public import P.M80787

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961.w883257
open v747052
universe u
variable {R : Type} [CommRing R] {M N : v747052.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def w127666 (Γ : M.Sub (Unit ⊕ Unit)) (f : M.W →ₗ[R] M.W) : Prop := ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f (x (.inl ()))

theorem w127666.v442004 {Γ Δ : M.Sub (Unit ⊕ Unit)} {f} (h : w127666 Γ f) (h' : w127666 Δ f) : Γ = Δ :=
  Sub.ext fun x => (h x).trans (h' x).symm

theorem w127666.v048687 {Γ : M.Sub (Unit ⊕ Unit)} {f g} (h : w127666 Γ f) (h' : w127666 Γ g) : f = g :=
  LinearMap.ext fun w => (h' (Sum.elim (fun _ => w) fun _ => f w)).1 ((h _).2 rfl)

theorem w127666.v333875 {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : w127666 Γ f) : Γ.map (w996693 R Sum.inl) = ⊤ :=
  top_unique fun y _ => Sub.w708436.2 ⟨Sum.elim y fun _ => f (y ()), (h _).2 rfl, rfl⟩

theorem w127666.v565515 {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : w127666 Γ f) :
    Γ ⊓ Sub.v663963 (w996693 R Sum.inl) ⊥ = ⊥ := bot_unique fun x hx => by
  have left : x (.inl ()) = 0 := congrFun (Sub.w336600.1 hx.2) ()
  have right : x (.inr ()) = 0 := by rw [(h x).1 hx.1, left, map_zero]
  funext k
  cases k
  exacts [left, right]

theorem w981084 {Γ : M.Sub (Unit ⊕ Unit)} (total : Γ.map (w996693 R Sum.inl) = ⊤)
    (single : Γ ⊓ Sub.v663963 (w996693 R Sum.inl) ⊥ = ⊥) : ∃ f, w127666 Γ f := by
  let p : Γ.1 →ₗ[R] M.W := LinearMap.proj (Sum.inl ()) ∘ₗ Γ.1.subtype
  have inj : Function.Injective p := (injective_iff_map_eq_zero p).2 fun x hx =>
    Subtype.ext (single.le ⟨x.2, Sub.w336600.2 (funext fun _ => hx)⟩)
  have surj : Function.Surjective p := fun w => by
    have mem : (fun _ => w) ∈ (Γ.map (w996693 R Sum.inl)).1 := total.ge trivial
    obtain ⟨x, hx, e⟩ := Sub.w708436.1 mem
    exact ⟨⟨x, hx⟩, congrFun e ()⟩
  let e := LinearEquiv.ofBijective p ⟨inj, surj⟩
  refine ⟨LinearMap.proj (Sum.inr ()) ∘ₗ Γ.1.subtype ∘ₗ e.symm.toLinearMap, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact congrArg (fun y : Γ.1 => y.1 (.inr ())) (e.symm_apply_apply ⟨x, hx⟩).symm
  · refine Set.mem_of_eq_of_mem (funext fun k => ?_) (e.symm (x (.inl ()))).2
    cases k
    exacts [(e.apply_symm_apply _).symm, hx]

theorem w127666.v987712 {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : w127666 Γ f) (φ : M.Hom N) : ∃ g, w127666 (φ.app _ Γ) g :=
  w981084 (by rw [← φ.w169061, h.v333875, φ.w922136])
    (by rw [← φ.w696044, ← φ.w884161, ← φ.w102243, h.v565515, φ.w696044])

def v908891 (Γ : M.Sub (Unit ⊕ Unit)) (a b : μ) : M.Sub μ := Γ.v663963 (w996693 R (Sum.elim (fun _ => a) fun _ => b))

theorem w127666.v915406 {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : w127666 Γ f) {a b : μ} {x} :
    x ∈ (v908891 Γ a b).1 ↔ x b = f (x a) := Sub.w336600.trans (h _)

theorem w562506 (φ : M.Hom N) (Γ : M.Sub (Unit ⊕ Unit)) (a b : μ) :
    φ.app μ (v908891 Γ a b) = v908891 (φ.app _ Γ) a b := φ.w884161 _ Γ

def w501406 (M : v747052.{u} R) (r : R) : M.Sub (Unit ⊕ Unit) :=
  Sub.v663963 (w996693 R Sum.inr - r • w996693 R Sum.inl) (⊥ : M.Sub Unit)

theorem w874504 (r : R) : w127666 (w501406 M r) (algebraMap R (Module.End R M.W) r) := fun x => by
  rw [w501406, Sub.v205885, w234840, w744018, w491894, w491894, Sub.v254729, Submodule.mem_bot,
    sub_eq_zero]
  exact ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩

theorem w974954 (φ : M.Hom N) (r : R) : φ.app _ (w501406 M r) = w501406 N r := by
  rw [w501406, φ.w884161, φ.w696044, w501406]

def w392234 (Γ Δ : M.Sub (Unit ⊕ Unit)) : M.Sub (Unit ⊕ Unit) :=
  (v908891 Δ (0 : Fin 3) 1 ⊓ v908891 Γ 1 2).map (w996693 R (Sum.elim (fun _ => 0) fun _ => 2))

theorem w127666.mul {Γ Δ : M.Sub (Unit ⊕ Unit)} {f g : Module.End R M.W} (hf : w127666 Γ f) (hg : w127666 Δ g) :
    w127666 (w392234 Γ Δ) (f * g) := fun x => Sub.w708436.trans <| by
  constructor
  · rintro ⟨y, ⟨h₁, h₂⟩, rfl⟩
    exact (hf.v915406.1 h₂).trans (congrArg f (hg.v915406.1 h₁))
  · intro hx
    refine ⟨![x (.inl ()), g (x (.inl ())), x (.inr ())], ⟨hg.v915406.2 rfl, hf.v915406.2 hx⟩, funext fun k => ?_⟩
    cases k <;> rfl

theorem w906875 (φ : M.Hom N) (Γ Δ : M.Sub (Unit ⊕ Unit)) :
    φ.app _ (w392234 Γ Δ) = w392234 (φ.app _ Γ) (φ.app _ Δ) := by
  rw [w392234, φ.w169061, φ.w102243, w562506, w562506, w392234]

def w687144 (Γ Δ : M.Sub (Unit ⊕ Unit)) : M.Sub (Unit ⊕ Unit) :=
  (v908891 Γ (0 : Fin 3) 1 ⊓ v908891 Δ 0 2).map
    (Matrix.fromRows (w996693 R fun _ => 0) (w996693 R (fun _ => 1) + w996693 R fun _ => 2))

theorem w127666.add {Γ Δ : M.Sub (Unit ⊕ Unit)} {f g : Module.End R M.W} (hf : w127666 Γ f) (hg : w127666 Δ g) :
    w127666 (w687144 Γ Δ) (f + g) := fun x => Sub.v501117.trans <| by
  simp only [w668979, w228837, w491894]
  constructor
  · rintro ⟨y, ⟨h₁, h₂⟩, rfl⟩
    exact congrArg₂ (· + ·) (hf.v915406.1 h₁) (hg.v915406.1 h₂)
  · intro hx
    refine ⟨![x (.inl ()), f (x (.inl ())), g (x (.inl ()))], ⟨hf.v915406.2 rfl, hg.v915406.2 rfl⟩,
      funext fun k => ?_⟩
    cases k
    exacts [rfl, hx.symm]

theorem w904733 (φ : M.Hom N) (Γ Δ : M.Sub (Unit ⊕ Unit)) :
    φ.app _ (w687144 Γ Δ) = w687144 (φ.app _ Γ) (φ.app _ Δ) := by
  rw [w687144, φ.w169061, φ.w102243, w562506, w562506, w687144]

def w835111 (G : M.Sub (ι ⊕ κ)) (A : M.Sub ι) : M.Sub κ := (G ⊓ A.v663963 (w996693 R Sum.inl)).map (w996693 R Sum.inr)
def w801108 (G : M.Sub (ι ⊕ κ)) (B : M.Sub κ) : M.Sub ι := (G ⊓ B.v663963 (w996693 R Sum.inr)).map (w996693 R Sum.inl)

section
variable {G : M.Sub (ι ⊕ κ)} {F : (ι → M.W) →ₗ[R] (κ → M.W)}
  (hG : ∀ x, x ∈ G.1 ↔ (fun k => x (.inr k)) = F fun i => x (.inl i))
include hG

theorem w238030 (A : M.Sub ι) : (w835111 G A).1 = A.1.map F := Submodule.ext fun y => Sub.w708436.trans
  ⟨fun ⟨x, hx, e⟩ => ⟨_, Sub.w336600.1 hx.2, ((hG x).1 hx.1).symm.trans e⟩,
    fun ⟨x, hx, e⟩ => ⟨Sum.elim x y, ⟨(hG _).2 e.symm, Sub.w336600.2 hx⟩, rfl⟩⟩

theorem w275222 (B : M.Sub κ) : (w801108 G B).1 = B.1.comap F :=
  Submodule.ext fun y => Sub.w708436.trans
    ⟨by rintro ⟨x, hx, rfl⟩
        exact Submodule.mem_comap.2 (Set.mem_of_eq_of_mem ((hG x).1 hx.1).symm (Sub.w336600.1 hx.2)),
      fun hy => ⟨Sum.elim y (F y), ⟨(hG _).2 rfl, Sub.w336600.2 hy⟩, rfl⟩⟩
end

theorem w896240 (φ : M.Hom N) (G : M.Sub (ι ⊕ κ)) (A : M.Sub ι) :
    φ.app κ (w835111 G A) = w835111 (φ.app _ G) (φ.app ι A) := by
  rw [w835111, φ.w169061, φ.w102243, φ.w884161, w835111]

theorem w629205 (φ : M.Hom N) (G : M.Sub (ι ⊕ κ)) (B : M.Sub κ) :
    φ.app ι (w801108 G B) = w801108 (φ.app _ G) (φ.app κ B) := by
  rw [w801108, φ.w169061, φ.w102243, φ.w884161, w801108]

def w556059 (ι : Type) [Fintype ι] (Γ : M.Sub (Unit ⊕ Unit)) : M.Sub (ι ⊕ ι) :=
  Finset.univ.inf fun i => v908891 Γ (.inl i) (.inr i)

theorem w127666.w911266 {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : w127666 Γ f) (x) :
    x ∈ (w556059 ι Γ).1 ↔ (fun i => x (.inr i)) = f.compLeft ι fun i => x (.inl i) := by
  simp only [w556059, Sub.w257107, Submodule.mem_finsetInf, Finset.mem_univ, forall_const, h.v915406]
  exact funext_iff.symm

theorem w256041 (φ : M.Hom N) (Γ : M.Sub (Unit ⊕ Unit)) : φ.app _ (w556059 ι Γ) = w556059 ι (φ.app _ Γ) := by
  simp only [w556059, φ.w801567, w562506]

def w434079 (Γ : κ → ι → M.Sub (Unit ⊕ Unit)) : M.Sub (ι ⊕ κ) :=
  (Finset.univ.inf fun p : κ × ι => v908891 (Γ p.1 p.2) (Sum.inl p.2 : ι ⊕ κ × ι) (.inr p)).map
    (Matrix.fromRows (w996693 R Sum.inl) (Matrix.fromCols 0 (w996693 R Prod.fst).transpose))

theorem w947683 {Γ : κ → ι → M.Sub (Unit ⊕ Unit)} {f : κ → ι → M.W →ₗ[R] M.W}
    (h : ∀ k i, w127666 (Γ k i) (f k i)) (x) :
    x ∈ (w434079 Γ).1 ↔ ∀ k, x (.inr k) = ∑ i, f k i (x (.inl i)) := by
  have fibre : ∀ (z : κ × ι → M.W) k, v089970 M.W (w996693 R Prod.fst).transpose z k = ∑ i, z (k, i) := fun z k => by
    classical
    simp [w830422, w996693, Fintype.sum_prod_type_right]
  simp only [w434079, Sub.v501117, Sub.w257107, Submodule.mem_finsetInf, Finset.mem_univ, forall_const,
    (h _ _).v915406, w668979, w015096, w237600, zero_add, w491894]
  constructor
  · rintro ⟨y, hy, rfl⟩ k
    exact (fibre _ k).trans (Finset.sum_congr rfl fun i _ => hy (k, i))
  · intro hx
    refine ⟨Sum.elim (fun i => x (.inl i)) fun p => f p.1 p.2 (x (.inl p.2)), fun _ => rfl, funext fun k => ?_⟩
    cases k with
    | inl i => rfl
    | inr k => exact (fibre _ k).trans (hx k).symm

theorem w381583 {A B : M.Sub Unit} (h : IsCompl A B) : ∃ (Γ : M.Sub (Unit ⊕ Unit)) (e : M.W →ₗ[R] M.W),
    w127666 Γ e ∧ ∀ w v, v = e w ↔ (fun _ => v) ∈ A.1 ∧ (fun _ => w - v) ∈ B.1 := by
  let Γ : M.Sub (Unit ⊕ Unit) := A.v663963 (w996693 R Sum.inr) ⊓ B.v663963 (w996693 R Sum.inl - w996693 R Sum.inr)
  have mem : ∀ x, x ∈ Γ.1 ↔ x ∘ Sum.inr ∈ A.1 ∧ x ∘ Sum.inl - x ∘ Sum.inr ∈ B.1 := fun x =>
    and_congr Sub.w336600 (by rw [SetLike.mem_coe, Sub.v205885, w234840, w491894, w491894])
  have total : Γ.map (w996693 R Sum.inl) = ⊤ := top_unique fun y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h.sup_eq_top.ge hy)
    exact Sub.w708436.2 ⟨Sum.elim (a + b) a, (mem _).2 ⟨ha, by simpa using hb⟩, rfl⟩
  have single : Γ ⊓ Sub.v663963 (w996693 R Sum.inl) ⊥ = ⊥ := bot_unique fun x hx => by
    have left : x ∘ Sum.inl = 0 := Sub.w336600.1 hx.2
    obtain ⟨ha, hb⟩ := (mem x).1 hx.1
    have right : x ∘ Sum.inr = 0 := h.inf_eq_bot.le ⟨ha, by simpa [left] using hb⟩
    funext k
    cases k
    exacts [congrFun left _, congrFun right _]
  obtain ⟨e, he⟩ := w981084 total single
  exact ⟨Γ, e, he, fun w v => (he (Sum.elim (fun _ => w) fun _ => v)).symm.trans (mem _)⟩

end w357961.w883257
