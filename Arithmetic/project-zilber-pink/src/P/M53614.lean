import P.M58933
import P.M90589

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w581521.w441269.S
open Matrix Complex w581521.L w581521.LT.M
open W (w039537 w093127 w137743 w997872)
open w926680 (w871141 w373212 w697109)
open LT.A (w509195 v921748)
open Top.U (w972854 w246276)
open w399838.w424436 (w961495 w013658 w705646 w785210 w061410 w389279 w774495 w244288 up w583709 w428646 w174985 w661304 w063907 w639463 w060798 w669405 w229536 w047662 w073037 w747043 w428210 w959608)
open w399838.w424436.w639392
open w399838.w060607 (w758391 w031921 w511838 w128281 w172116)
theorem w380824 {𝔉 𝔊 : ℕ → ℕ} (hg : w961495 𝔉 𝔊) (ln : w013658 𝔉) : w399838.w424436.w460411 𝔊 :=
    fun D J E ι _ _ h ν 𝔪 ρ m β ϱ ψ a z n M N₀ H H' φ φ' J' w196975 w123794 w389179 U U' e b₀ ci cm sβ R' R u r => by
  obtain ⟨u, w280407, w631462, w586492⟩ := u
  have l := w389279 hg.1 N₀
  have := w934953 R
  obtain ⟨K, γ, α, δ, k⟩ := v457408 M
  obtain ⟨e', (r' : w987681 β _ e')⟩ := k.f.w200996 (w026421 U')
  have q := w461786 r'
  obtain ⟨e1, e2, -⟩ := k.w865818 r'
  obtain ⟨u1, w780697, w991243, u4⟩ := u.sub
  obtain ⟨Ψ, w603763, hΨ⟩ := w577050 hg.1 (w774495 hg.1 b₀) (ci.trans l) k.f (cm.trans l) (sβ.mono l) (w868153 hg.1 b₀ ln k.f cm sβ)
    ((w466488 k.f).trans (cm.trans l)) fun p q => ⟨(w631462 p q).1.trans l, fun w => ((w631462 p q).2 w).trans (Int.ofNat_le.2 l)⟩
  have w302158 := w399838.w424436.w943200.mono (hg.v858917 N₀ 2) (w011156 hg.1 b₀ ln ci k.f cm sβ (X := v424999 U') (w711113 b₀ fun p => by
    split_ifs; exacts [w428646 b₀, w031921 (w583709 b₀)]) r')
  extract_lets Γ at w586492
  replace hΨ : ∀ g X, Q β X g → Q β (fun σ => Γ (X σ)) (Ψ.map (MvPolynomial.aeval fun i => g i.1 i.2)) := hΨ
  have o : ∀ (σ : w509195) Y, Γ (v388347 σ Y) = v388347 σ (Γ Y) := fun σ Y => by simp only [Γ, ← w123134, w562229]
  clear_value Γ
  refine ⟨e', w484738 ((w709852 _ _).trans (k.f.ext (q.mul (w461786 r)) q fun _ => ?_)), fun b y => ?_, w924060 (fun w₀ => ⟨⟨e1, e2, w675924 k R q fun t => by
    rwa [w831643], fun x y => R.inj x fun σ => u4 _ (R.ran _) ?_⟩, fun c => w796453 k R q u.iso, w₀.2.imp fun _ => And.right⟩)
    ⟨w302158, Ψ, fun i j => w172116 (w603763 i j) (hg.v858917 N₀ 8), fun g G hG s1 s2 w624511 w886459 w407511 => ?_⟩⟩
  · rw [v424999, v424999, diagonal_mul_diagonal]
    refine congrArg _ (funext fun p => ?_)
    by_cases d : p ∈ U' <;> simp [d, @u1 p]
  · obtain ⟨X, v, y⟩ := w273470 k R' y
    exact k.f.ext (v.mul q) (q.mul v) fun σ => by simpa only [map_mul, w704289, w831643] using congrArg (v388347 σ) (w991243 _ (y σ))
  · simpa only [map_mul, v132842, w704289, w831643, map_zero, RingEquiv.symm_symm] using congrArg (v388347 σ)
      (k.f.inj ((w011492 k x).mul q) .v665726 y σ.symm)
  obtain ⟨X, v⟩ := w903396 k q s2 w624511
  have w522673 := hΨ g X v
  rw [← hG] at w522673
  have y := fun t => w586492.2 (v388347 (K.s t).symm (X (K.s t))) (by
    simpa only [map_mul, map_sub, map_one, w831643] using congrArg (v388347 (K.s t).symm)
      (k.f.inj (v.mul (Q.v122109.v121055 q)) (Q.v122109.v121055 q) s2 (K.s t))) (w695781 k R q v w624511 t) (w893716 k v w886459 t) (k.f.spec v w407511 _)
  simp only [o] at y
  have s := w759872 k R v w522673 s1 o fun t => (y t).2.2.2
  have R₁ : w254209 D J E h ν 𝔪 (ρ ∘ₗ (w871141 (1 : w427199 D.n ℚ)).mulVecLin) := by
    rw [show w871141 (1 : w427199 D.n ℚ) = 1 from Top.U.w568596, mulVecLin_one, LinearMap.comp_id]; exact M.w744206.1
  refine ⟨fun d => k.f.ext w522673 .v122109 fun σ => by rw [k.f.inj v .v122109 d σ, w586492.1], k.f.ext' (w522673.mul q) (v.mul q) fun t => by
    simpa only [map_mul, w704289, w831643] using congrArg (v388347 (K.s t)) (y t).1, s, fun c b => ?_, fun x => ?_,
    w831843 k R w522673 s fun t => (y t).2.2.1 _ R.mem.2.2.1.lie⟩
  · obtain ⟨X', v', b⟩ := w273470 k R b
    exact k.f.ext' (v'.mul w522673) (w522673.mul v') fun t => by
      simpa only [map_mul, w704289] using congrArg (v388347 (K.s t)) ((y t).2.1 _ (b (K.s t)))
  · simpa only [show w871141 (1 : w427199 D.n ℚ) = 1 from Top.U.w568596, one_mulVec] using w831843 k R₁ w522673 s (fun t => (y t).2.2.1 _
      fun Y b => M.w744206.1.mem.2.2.1.lie _ ((R.lift Y b).elim fun x d => (congrArg (· ∈ 𝔪) d.1).mp (M.w744206.1.ran _))) x
end w581521.w441269.S
