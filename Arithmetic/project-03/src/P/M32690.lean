module
public import P.M13695

@[expose] public section

namespace w439130.w611278.v160468

variable {B S R K C : Type} [CommRing B] [CommRing S] [CommRing R] [CommRing K]

private theorem w772770 [Algebra R K] (x : C → Kˣ) (a c : C) :
    ((x a * (x c)⁻¹ : Kˣ) : K) ∈ w709580 R x c :=
  Algebra.subset_adjoin ⟨a, rfl⟩

private theorem w848919 [Algebra S K] {x : C → Sˣ} {y : C → Kˣ}
    (hy : ∀ a, (y a : K) = algebraMap S K (x a)) (a c : C) :
    algebraMap S K ((x a * (x c)⁻¹ : Sˣ) : S) = ((y a * (y c)⁻¹ : Kˣ) : K) := by
  obtain rfl : y = fun a => Units.map (algebraMap S K : S →* K) (x a) :=
    funext fun a => Units.ext (hy a)
  rw [← map_inv, ← map_mul]
  rfl

private theorem w947273 [Algebra R K] [Algebra S K] {x : C → Sˣ}
    {y : C → Kˣ} (hy : ∀ a, (y a : K) = algebraMap S K (x a)) (c : C) :
    w709580 R y c =
      Algebra.adjoin R (algebraMap S K '' Set.range fun a => ((x a * (x c)⁻¹ : Sˣ) : S)) := by
  rw [w709580, ← Set.range_comp]
  simp only [Function.comp_def, w848919 hy]

private theorem w415217 [Algebra B S] [Algebra B R] [Algebra B K]
    [Algebra R K] [Algebra S K] [IsScalarTower B R K] [IsScalarTower B S K] {x : C → Sˣ}
    {y : C → Kˣ} (hy : ∀ a, (y a : K) = algebraMap S K (x a)) (c : C) {v : S}
    (w573381 : v ∈ w709580 B x c) : algebraMap S K v ∈ w709580 R y c := by
  rw [w947273 hy]
  unfold w709580 at w573381
  induction w573381 using Algebra.adjoin_induction with
  | mem v w573381 => exact Algebra.subset_adjoin (Set.mem_image_of_mem _ w573381)
  | algebraMap b =>
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply B R K]
    exact Subalgebra.algebraMap_mem _ _
  | add v w _ _ w573381 hw => rw [map_add]; exact add_mem w573381 hw
  | mul v w _ _ w573381 hw => rw [map_mul]; exact mul_mem w573381 hw

private theorem w299984 [Algebra B S] [Algebra B R] [Algebra B K]
    [Algebra R K] [Algebra S K] [IsScalarTower B R K] [IsScalarTower B S K]
    [Algebra.IsPushout B R S K] : Algebra.adjoin R (Set.range (algebraMap S K)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  refine (Algebra.IsPushout.out (R := B) (S := R) (R' := S) (S' := K)).inductionOn z
    (fun v => Algebra.subset_adjoin ⟨v, rfl⟩) (fun r _ hz => Subalgebra.smul_mem _ hz r)
    fun _ _ hz hw => add_mem hz hw

private theorem w507510 [Algebra B S] [Algebra R K] [Algebra S K]
    (w502249 : w713984) {x : C → Sˣ} {y : C → Kˣ} {o : C} (hxo : x o = 1)
    (hy : ∀ a, (y a : K) = algebraMap S K (x a)) (c c' : C) (v : S)
    (w573381 : v ∈ w709580 B x c) :
    ∃ τ ∈ w709580 B x c', τ * v ∈ w709580 B x c' ∧
      ∃ θ ∈ w709580 R y c ⊔ w709580 R y c', θ * algebraMap S K τ = 1 := by
  obtain ⟨N, hN⟩ := (w502249 B S C x o hxo).2 c c' v w573381
  refine ⟨_, pow_mem (w772770 x c c') N, hN, ((y c' * (y c)⁻¹ : Kˣ) : K) ^ N,
    Algebra.mem_sup_left (pow_mem (w772770 y c' c) N), ?_⟩
  rw [map_pow, w848919 hy, ← mul_pow, ← Units.val_mul,
    show y c' * (y c)⁻¹ * (y c * (y c')⁻¹) = 1 by group, Units.val_one, one_pow]

theorem w061008 : w140061 := by
  intro hsplit w502249 w197245 hframe B S R K C _ _ _ _ _ _ _ _ _ _ _ _ _ _ g n n' 𝔞 x y o e hn hxo
    hy hadj hsmooth w430188 w637352 hinj w721131 w307406
  have hyo : y o = 1 := Units.ext (by rw [hy, hxo, Units.val_one, map_one, Units.val_one])
  obtain ⟨D, w788733, w261380, w028350⟩ := hframe B S g e
  choose F hF w760896 using fun a => w197245 B S R K (D a)
  refine ⟨{
    base := algebraMap B R
    red := algebraMap S K
    w539188 := fun b =>
      (IsScalarTower.algebraMap_apply B S K b).symm.trans (IsScalarTower.algebraMap_apply B R K b)
    injective := hinj
    w195292 := w299984 (B := B)
    lt := hn
    w360106 := w709580 B x
    w667821 := w709580 R y
    overlap := fun c c' => w709580 R y c ⊔ w709580 R y c'
    pole := fun c => ((y c)⁻¹ : Kˣ)
    origin := o
    w020495 := fun c => by
      simpa [hyo] using w772770 (R := R) y o c
    w714603 := by simp [hyo]
    w851562 := fun c _ w573381 => w415217 hy c w573381
    w132310 := fun _ _ => le_sup_left
    w688714 := fun _ _ => le_sup_right
    exists_unit := (w502249 B S C x o hxo).1 hadj
    w732714 := w507510 w502249 hxo hy
    smooth := hsmooth
    w452204 := D
    field := F
    w056959 := hF
    w995902 := fun a c z hz => by
      have hs : ∀ v ∈ Set.range fun b => ((x b * (x c)⁻¹ : Sˣ) : S),
          D a v ∈ Algebra.adjoin B (Set.range fun b => ((x b * (x c)⁻¹ : Sˣ) : S)) :=
        fun v w573381 => w028350 _ (by rintro _ ⟨b, rfl⟩ a'; exact w430188 c b a') a v
          (Algebra.subset_adjoin w573381)
      rw [w947273 hy] at hz ⊢
      exact w760896 a _ hs z hz
    coframe := e
    expand := w788733
    dual := fun c a => by
      obtain ⟨m, u, v, huv, he⟩ := w637352 c a
      exact ⟨m, u, v, huv, w261380 a m u v he⟩
    cech := hsplit R K C 𝔞 y o n w721131 hyo w307406 },
    rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl, fun a v => ?_⟩
  rw [w788733 v, e.repr_sum_self]

end w439130.w611278.v160468
