import P.M34315
import P.M03807
import P.M31581
import P.M83926
import P.M62117
import P.M53136

set_option autoImplicit false
noncomputable section
namespace w399838.w930260.w027281
open w581521 Matrix
open w581521.W (w039537 w748115 v699051)
open K (w219439 o097893)
open w561525.w027281 (w479638 w620145 w034230)
variable {D : w063846} {R : ℕ}
theorem w610298 (p : 0 < R) (k : |(w825663 D.L ℤ).det| ≤ R) : w748115 D D 1 R R :=
  ⟨⟨1, one_pos, p, fun i j => by rw [one_apply]; split_ifs <;> rfl⟩, rank_one.trans (Fintype.card_fin _),
    fun x => by rw [one_mul, mul_one, one_mulVec], fun y m => Set.mem_of_eq_of_mem ((congrArg (· *ᵥ y) L.w261683).trans (one_mulVec y)) m, k,
    fun x _ => Submodule.subset_span ⟨1, x, fun _ => (one_mul _).trans (mul_one _).symm, by rw [one_mulVec, one_mulVec]⟩⟩

variable [Sc] {F : ℕ → ℕ}
variable (F) in
def Top : Prop := ∀ h ≤ 104, ∀ R, w524132 R → w779882 (v836415 h) R ≤ F R
variable (K : Top F)
include K
theorem w777212 (h : w926680.w902960) : w651187.w109347 F := fun D R s a =>
  ((h D a D.n).v651521 ⟨w428210.2 s, s.2.1.1⟩).imp fun _ u => ⟨le_trans u.1 (K 48 (by omega) R s.1), u.2⟩
theorem v763995 (h : w926680.w156051) : w651187.w734109 F := fun n R b l =>
  ((h n).v651521 ⟨l, trivial⟩).imp fun _ u => ⟨le_trans u.1 (K 56 (by omega) R b), u.2⟩
variable (g : w265480 F) (emb : w926680.w878285) (w345994 : w926680.w416958) (w128737 : w643685.w451561)
include g emb w345994 w128737
theorem w277309 (c : w424436.v782114 R D) (k : |(w825663 D.L ℤ).det| ≤ R) : w561525.w539048 (w733626 F) D R := by
  obtain ⟨y, t, c⟩ := c
  obtain ⟨cr, w283547⟩ := w787921 c
  have w130284 : w926680.v468098 D y t := let ⟨_, _, _, _, _, _, d⟩ := cr; d.cut
  have sd := w428210.1 w283547.1.1.1
  have n : D.n ≤ R := sd.2.1.1
  have w785338 : R ≤ F R := (w399838.K.P.w214441 9 R).trans (g.le R)
  have w910061 := w610298 (lt_of_lt_of_le (by decide) sd.1) k
  have ex : W.w213904 D 1 t t := fun i => ⟨(mul_one _).trans (one_mul _).symm, (w130284.inv i).2.2.1⟩
  obtain ⟨c₁, l₁, h₁⟩ := (w345994 D y t w130284 D.n).v651521 ⟨w283547.1, n, trivial⟩
  obtain ⟨c₃, l₃, h₃⟩ := (w128737 D y t cr D.n).v651521 ⟨w283547, n, trivial⟩
  obtain ⟨w₀, l₀, w579066, h₃⟩ := h₃.v651521 ⟨w283547, n, trivial⟩
  replace l₀ : w₀ ≤ F R := le_trans l₀ (K 104 (by omega) R sd.1)
  obtain ⟨c₂, l₂, h₂⟩ := (emb w₀ w579066 D y t w130284 D.n).v651521 (R := F R) ⟨(w065886 D y t).mono w283547.1 w785338, n.trans w785338, l₀⟩
  replace l₁ : c₁ ≤ F R := le_trans l₁ (K 56 (by omega) R sd.1)
  replace l₃ : c₃ ≤ F R := le_trans l₃ (K 104 (by omega) R sd.1)
  replace l₂ : c₂ ≤ F (F R) := le_trans l₂ (K 56 (by omega) _ (le_trans sd.1 w785338))
  obtain ⟨⟨_, _, h₁⟩, _, _, h₂⟩ := And.intro h₁.w570199 h₂.w570199
  replace h₁ := h₁ D 1 R t w130284.w996675.1 le_rfl w910061 ex
  replace h₂ := h₂ D 1 R t w130284.w996675.1 le_rfl w910061 ex
  replace h₃ := h₃ D 1 R t w130284.w996675.1 le_rfl w910061 ex
  have N : ∀ B, R ≤ B → ∀ a ≤ B, (R + B + a + 2) ^ c₁ ≤ w733626 F B ∧ (R + a + 2) ^ c₂ ≤ w733626 F B ∧ ∀ w ≤ (R + a + 2) ^ c₂,
      (R + a + w + 2) ^ c₃ ≤ w733626 F B ∧ A 1 ((R + a + w + B + 2) ^ c₃) ≤ w733626 F B := fun B b a l => by
    obtain ⟨s, e, -, w537118⟩ := w479638 g (le_trans sd.1 b)
    have : w219439 s B 0 := ⟨(e 0).ge⟩
    have : w219439 s R 0 := ⟨b.trans (e 0).ge⟩
    have : w219439 s a 0 := ⟨l.trans (e 0).ge⟩
    have : w219439 s c₁ 1 := ⟨l₁.trans ((g.mono b).trans (e 1).ge)⟩
    have : w219439 s c₃ 1 := ⟨l₃.trans ((g.mono b).trans (e 1).ge)⟩
    have : w219439 s c₂ 2 := ⟨l₂.trans ((g.mono (g.mono b)).trans (e 2).ge)⟩
    rw [show w733626 F B = s.v836415 99 from (e 99).symm]
    refine ⟨o097893 s _ _, o097893 s _ _, fun w u => ?_⟩
    have : w219439 s w 3 := ⟨u.trans (o097893 s _ _)⟩
    exact ⟨o097893 s _ _, (ack_mono_right 6 (o097893 s _ 9)).trans ((w537118 1 9 1 (by omega)).trans s.up)⟩
  refine ⟨t 0, fun B b => ⟨fun Γ j l f u v => h₁ Γ B j _ f u (N B b j l).1 v, fun M L => ?_⟩⟩
  obtain ⟨w, d, em⟩ := h₂ M L.1 L.2.1
  refine ⟨w, fun r z u v => w620145 (em r z u v) (N B b M L.2.2).2.1, fun B' b' => ?_⟩
  obtain ⟨r, z, w', v, li, sp, u, nz, p⟩ := h₃ M w B' L.1 L.2.1 d
  have E := em r z li sp
  have lw := le_of_add_le_left E.pos.2.2.2.2
  refine ⟨r, z, w', v, li, sp, u.trans ((N B b M L.2.2).2.2 w lw).1, nz, fun l x a1 a2 a3 w560602 => ?_⟩
  obtain ⟨z0, s, s0, q⟩ := p l x a1 a2 a3 w560602 (w632733.K.w096560 E a3.1.1)
  exact w034230 ⟨z0, s, s0, fun i => w643685.P.v599770 (q i) (le_of_eq (by push_cast; rfl))⟩ ((N B' (le_trans b b') M (L.2.2.trans b')).2.2 w lw).2
theorem w272452 {E : ℕ → ℕ} (e : ∀ R, E R ≤ F R) (w409519 : w424436.w013910 E) : w561525.w372395 (w733626 F) := fun D R s h => by
  have l : E R ≤ w733626 F R :=
    (e R).trans (Function.monotone_iterate_of_id_le (fun x => (w399838.K.P.w214441 9 x).trans (g.le x)) (show 1 ≤ 99 by omega) R)
  by_cases c : ∃ g m, Nonempty (w174642.v748001 D.L D.y₀ g m)
  · obtain ⟨a, a1, m, m1, c, c1, c2, w915672⟩ := w409519.2 D R s h c
    exact .inl ⟨a, a1.trans l, m, m1.trans l, c, fun i j k => w758391 (c1 i j k) l, fun i j k => w758391 (c2 i j k) l,
      fun i => w758391 (w915672 i) l⟩
  obtain ⟨D', ι, X, x, ⟨-, -, _, ⟨sd, -⟩, -⟩, cr, b, q⟩ := w409519.1 D R s h c
  have k := b.2.2.2.2.1.trans (Nat.cast_le.2 x)
  obtain ⟨t, z⟩ := w277309 K g emb w345994 w128737 cr k
  obtain ⟨_, _, _, _, _, _, _, _, ⟨d, -⟩, -⟩ := cr
  exact .inr ⟨D', ι, w428210.1 ((w943200 D').mono (w428210.2 sd) l), d.cut.w996675.1, fun i j => w758391 (q i j) l,
    ⟨w569026.w708367.w278755 b.1 (le_trans (le_trans (by decide) sd.1) l), b.2.1, b.2.2.1, b.2.2.2.1, k.trans (Nat.cast_le.2 l), b.2.2.2.2.2⟩,
    t, fun B u => z B (le_trans l u)⟩

omit K g emb w345994 w128737 [Sc]
theorem w308532 (g : w265480 F) (i : ℕ) : w265480 (w733626^[i] F) ∧ ∀ R, F R ≤ w733626^[i] F R := by
  have l : ∀ R, F R ≤ F^[99 ^ i] R :=
    Function.monotone_iterate_of_id_le (fun x => (w399838.K.P.w214441 9 x).trans (g.le x)) (Nat.one_le_pow i 99 (by decide))
  rw [w433148]
  exact ⟨⟨g.mono.iterate _, fun R => (g.le R).trans (l R)⟩, l⟩
theorem w116560 (g : w265480 F) {i : ℕ} (l : 728 ≤ i) : @Top (v081207 g) (w733626^[i] F) := fun _ _ R _ => w110858 g (by omega) R
theorem w176281 (g : w265480 F) (h : @w926680.w902960 (v081207 g)) : w651187.w109347 (w733626^[784] F) := @w777212 (v081207 g) _ (w116560 g (by omega)) h
theorem w824542 (g : w265480 F) (h : @w926680.w156051 (v081207 g)) : w651187.w734109 (w733626^[784] F) := @v763995 (v081207 g) _ (w116560 g (by omega)) h
theorem w696105 (g : w265480 F) (emb : @w926680.w878285 (v081207 g)) (w345994 : @w926680.w416958 (v081207 g)) (w128737 : @w643685.w451561 (v081207 g)) (w409519 : w424436.w013910 F) :
    w561525.w372395 (w733626^[784] F) := (congrArg w561525.w372395 (Function.iterate_succ_apply' w733626 783 F)).mpr
  (@w272452 (v081207 g) _ (w116560 g (by omega)) (w308532 g 783).1 emb w345994 w128737 _ (w308532 g 783).2 w409519)

end w399838.w930260.w027281
