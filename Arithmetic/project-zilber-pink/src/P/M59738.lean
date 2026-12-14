import P.M17472
import P.M72879

set_option autoImplicit false
noncomputable section
namespace w581521.LT.A
open Matrix w581521.L w581521.Lie Complex
open w581521.w441269 (w254209 w892880 w853093 v201174 v424999 w514042 v568754 w145145 w022185 v080436 w934137 w691908)
open w581521.W (w039537 w093127 w137743)
open w581521.w926680 (w871141)
open w399838 (w524132 w599178 w123946)
open w399838.w424436 (w734571 w892023 w013658 w785210 w287672 w676976 w961495 w174985 w229536 w639463 w931953 w583709 w244288 up w959608 w428210)

section
variable {n r : ℕ} {L : w148367 n} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ}
theorem w279396.w288164 {e f : Fin r → w295602 n ℂ} {c : Fin r → ℂ} (t : w279396 L E A e f c) (cm : w296332 E) (w133764 : w661643 A ∧ 0 < r) (F : w890150 L E e f)
    {J : w295602 n ℝ} {μ : w509195 → Fin r → ℤ} (h : ∀ σ i, B L (v337716 J) (S σ (e i)) = (I * μ σ i) • S σ (e i)) {U : w508236 n}
    (s : Lie.Sub L (v015092 U)) (m : ∀ σ i, S σ (e i) ∈ v015092 U) (g : ∀ W, (∀ σ, ∀ x ∈ w492572 L e f, S σ x ∈ W) → v015092 U ≤ W) :
    ∃ P : w290982 L J E A U, P.v359527 ∧ P.μ = μ ∧ P.e = e ∧ P.f = f := by
  refine ⟨⟨e, f, c, μ, w133764, fun i => ⟨t.e0 i, fun k => ⟨t.w470490 i k, t.w187845 i k⟩, t.w302158 i⟩, fun i j =>
    ⟨(t.he i j).trans (Int.cast_smul_eq_zsmul ℂ _ _), t.w160708 i j⟩, h, fun σ i j => ?_, ⟨⟨s, m⟩,
    fun W w => g W fun σ x a => w555336 w.1 (fun i => ⟨w.2 σ i, by
      rw [t.v785579]; exact W.smul_mem _ (w.2 _ i)⟩) a⟩, fun W w247127 w187560 σ i j => (F σ).elim
    (fun p => w418082 w247127 w187560 (w073974 (t.w670427 cm p (w706950 i)) (w706950 j))) fun p => Set.mem_of_eq_of_mem (p i j).1 W.zero_mem⟩, F, rfl, rfl, rfl⟩
  show B L (S σ (B L (e i) (f i))) (B L (e j) (f j)) = 0
  by_cases p : v921748 E σ (.refl ℂ)
  · rcases v921748.v224196 cm p.symm with k | k
    · rw [((t.w470490 i).w059037 (t.w187845 i)).congr k]; exact t.v674267 i j
    · rw [((t.w470490 i).w059037 (t.w187845 i)).conj k, show S w391106 (S (.refl ℂ) (B L (e i) (f i))) = _ from t.v156606 i, map_neg, LinearMap.neg_apply,
        t.v674267, neg_zero]
  · exact t.w067924 F p (w073974 (w706950 i) (w582439 i)) (w073974 (w706950 j) (w582439 j))
end

variable {D : w063846} {J : w295602 D.n ℝ} {E : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : w509195 → ι → ℤ}
  {𝔪 w123794 : Submodule ℂ (w892880 ι)} {ρ : w295602 D.n ℂ →ₗ[ℂ] w892880 ι} {Φ G : ℕ → ℕ} {N : ℕ}
section
variable (R : w254209 D J E h ν 𝔪 ρ) (ln : w013658 Φ) (b₀ : w524132 N) (c₀ : D.n ≤ N) (s₀ : ∀ k, w399838.w424436.w943200 N (ρ (Pi.single k 1)))
include R ln b₀ c₀ s₀
theorem w599273 {x : w295602 D.n ℂ} (a : x ∈ w925012 E ρ) (v : w399838.w424436.w943200 N (ρ x)) : w734571 (Φ N) x := by
  let M : Matrix ({σ : w509195 // σ = .refl ℂ ∨ ¬ v921748 E σ (.refl ℂ)} × ι × ι) (Fin D.n) ℂ :=
    of fun l k => l.1.1.symm (ρ (Pi.single k 1) l.2.1 l.2.2)
  have e : ∀ y l, (M *ᵥ y) l = l.1.1.symm (ρ (S l.1.1 y) l.2.1 l.2.2) := fun y l => by
    rw [w945440, map_sum, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, mul_comm]
    exact congrArg (· * _) (l.1.1.symm_apply_apply _).symm
  have w743629 : w734571 N (M *ᵥ x) := fun ⟨⟨σ, p⟩, i, j⟩ => by
    rw [e]
    show w123946 N (σ.symm (ρ (S σ x) i j))
    rcases p with rfl | p
    · exact v i j
    · rw [(w249330.1 a σ).resolve_left p, Matrix.zero_apply, map_zero]
      exact w399838.w060607.w031921 (w583709 b₀)
  obtain ⟨y, u, t, -⟩ := ((ln N _ _ M _ ⊤ b₀ ((Fintype.card_fin _).trans_le c₀) (fun l k => w174985 l.1.1.symm.toRingHom (s₀ k _ _)) w743629).1
    fun _ => ⟨IntermediateField.mem_top, fun _ => IntermediateField.mem_top⟩).2 x rfl
  have k : ∀ σ : w509195, σ = .refl ℂ ∨ ¬ v921748 E σ (.refl ℂ) → ρ (S σ y) = ρ (S σ x) := fun σ p => Matrix.ext fun i j =>
    σ.symm.injective ((e y (⟨σ, p⟩, i, j)).symm.trans ((congrFun u _).trans (e x _)))
  exact w065197 R (w249330.2 fun σ => (em _).imp_right fun p => (k σ (.inr p)).trans ((w249330.1 a σ).resolve_left p)) a (k _ (.inl rfl)) ▸ t
theorem w562946 (a2 : w810138.F.w410957) (le : w123794 ≤ 𝔪) {N₀ : ℕ} (w902116 : w892023 N₀ E h ν w123794) (l : N₀ ≤ N) : ∃ (V : w508236 D.n) (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (P : w290982 D.L J E A V), P.v359527 ∧ Aᵀ = A ∧ 2 ≤ r ∧
    (∃ σ, P.μ σ ≠ 0) ∧ (∀ v, v ∈ v015092 V ↔ ∀ σ, ρ (S σ v) ∈ w123794) ∧ (∀ x ∈ w925012 E ρ, ρ x ∈ w123794 → x ∈ v015092 V) ∧
      ∀ i, w734571 (Φ N) (P.e i) ∧ w734571 (Φ N) (P.f i) := by
  have cm := R.mem.2.1
  obtain ⟨r, A, e, c, μ, w586492, g1, g2, w731638, w969539, w120277, w393090, ⟨w002667, w817409⟩, w029795⟩ := w902116
  choose x x1 w838305 using fun i => w977379 R (le (w817409 i).1)
  choose y w223984 y2 using fun i => w977379 R (le (w817409 i).2)
  have t : w279396 D.L E A x y c := ⟨fun i => (w393090 i).1, fun i z => (w393090 i).2.1 (by rw [← w838305, z, map_zero]),
    fun i => w328083 R a2 (x1 i) (by rw [w838305]; exact (w393090 i).2.2.1), fun i => w328083 R a2 (w223984 i) (by rw [y2]; exact fun p q => (w393090 i).2.2.1 q p),
    fun i => w065197 R (w367187 w598919 (x1 i)) (Submodule.smul_mem _ _ (w223984 i)) (w196634 R (by
      rw [map_smul, w838305, y2, mul_smul_comm]; exact (w393090 i).2.2.2.1)),
    fun i j => w065197 R (w575322 R _ (x1 i)) (Submodule.smul_mem _ _ (x1 i)) (by
      rw [w904744 R, w904744 R, map_smul, w838305, w838305, y2, Int.cast_smul_eq_zsmul]; exact ((w393090 i).2.2.2.2.2 j).2),
    fun i j d => w065197 R (w575322 R _ (w223984 j)) (zero_mem _) (by rw [w904744 R, w838305, y2, (((w393090 i).2.2.2.2.2 j).1 d).2, sub_self, map_zero])⟩
  have F : ∀ σ, ¬ v921748 E σ (.refl ℂ) → ∀ u ∈ w925012 E ρ, ∀ v ∈ w925012 E ρ, B D.L (S σ u) v = 0 := fun σ p u a v b =>
    w065197 R (w575322 R _ b) (zero_mem _) (by rw [w904744 R, (w249330.1 a σ).resolve_left p]; simp)
  have w582664 : Lie.Sub D.L (w123794.comap ρ) := fun u a v b => Submodule.mem_comap.2 (by rw [w059037, R.lie]; exact w002667 _ a _ b)
  have w247127 : w492572 D.L x y ≤ w925012 E ρ := w418082 (fun u _ v b => w575322 R u b) fun i => ⟨x1 i, w223984 i⟩
  have w187560 : w492572 D.L x y ≤ w123794.comap ρ := w418082 w582664 fun i => ⟨Submodule.mem_comap.2 (by rw [w838305]; exact (w817409 i).1),
    Submodule.mem_comap.2 (by rw [y2]; exact (w817409 i).2)⟩
  have w850106 : ∀ u ∈ w925012 E ρ, ρ u ∈ w123794 → u ∈ w492572 D.L x y := fun u a b => by
    obtain ⟨v, c, d⟩ := w029795 (a := (w492572 D.L x y).map ρ) ⟨by
      rintro _ ⟨u, a, rfl⟩ _ ⟨v, b, rfl⟩
      exact ⟨_, w073974 a b, w904744 R u v⟩, fun i => ⟨⟨_, w706950 i, w838305 i⟩, _, w582439 i, y2 i⟩⟩ b
    rwa [← w065197 R (w247127 c) a d]
  have mv : ∀ v, v ∈ ⨅ σ : w509195, (w123794.comap ρ).comap (S σ) ↔ ∀ σ, ρ (S σ v) ∈ w123794 := fun v => by
    simp only [Submodule.mem_iInf, Submodule.mem_comap]
  obtain ⟨V, hV⟩ := w566004 a2 fun τ v a => (mv _).2 fun σ => (mv v).1 a (τ.trans σ)
  rw [← hV] at mv
  have w392929 : ∀ u ∈ w492572 D.L x y, u ∈ v015092 V := fun u a => (mv u).2 fun σ => (w249330.1 (w247127 a) σ).elim (fun p => w187560 (t.w670427 cm p a))
    fun z => by rw [z]; exact zero_mem _
  obtain ⟨P, p1, rfl, rfl, rfl⟩ := t.w288164 cm ⟨⟨t.two, fun i j d => (((w393090 i).2.2.2.2.2 j).1 d).1, ⟨1, fun _ => one_pos, by
      rwa [show diagonal 1 = (1 : Matrix (Fin r) (Fin r) ℤ) from rfl, mul_one]⟩, w969539⟩, by omega⟩
    (fun σ => (em _).imp_right fun p i j => ⟨F σ p _ (x1 i) _ (x1 j), F σ p _ (x1 i) _ (w223984 j)⟩) (J := J) (μ := μ) (fun σ i => by
      rw [← w233855 σ (v337716 J), ← w474321, w065197 R (w575322 R (S σ.symm (v337716 J)) (x1 i)) (Submodule.smul_mem _ (σ.symm (I * μ σ i)) (x1 i)) ((R.w375690 σ _).trans (by
        rw [map_smul, w838305, (w393090 i).2.2.2.2.1, map_mul, map_intCast, mul_smul, Int.cast_smul_eq_zsmul])), w768669, σ.apply_symm_apply])
    (U := V) (fun u a v b => (mv _).2 fun σ => w176082 w582664 σ u ((mv u).1 a σ) v ((mv v).1 b σ)) (fun σ i => w259228 σ _ (w392929 _ (w706950 i)))
    fun W a v b => by
      obtain ⟨T, hT⟩ := w119646 R
      choose u u1 w780697 using fun σ : w509195 => w977379 R (R.ran (S σ.symm v))
      rw [w729313 R (x := v) (y := ∑ σ ∈ T, S σ (u σ)) fun τ => ?_]
      · exact sum_mem fun σ _ => a σ _ (w850106 _ (u1 σ) (by rw [w780697]; exact (mv v).1 b _))
      obtain ⟨σ, -, p, e⟩ := hT τ
      have := w131665 R p (x := S σ.symm v - u σ) (by rw [map_sub, w780697, sub_self])
      rwa [map_sub, map_sub, sub_eq_zero, ← e u u1, ← w589823 τ σ, w233855] at this
  exact ⟨V, r, A, P, p1, g2, g1, w120277, mv, fun u a b => w392929 u (w850106 u a b), fun i =>
    ⟨w599273 R ln b₀ c₀ s₀ (x1 i) (w838305 i ▸ (w586492 i).mono l), w599273 R ln b₀ c₀ s₀ (w223984 i) (y2 i ▸ fun p q => (w586492 i).mono l q p)⟩⟩
end

def w842049 (J : w295602 D.n ℝ) (V : w508236 D.n) (H : w063846) (α : Matrix (Fin D.n) (Fin H.n) ℚ) : Prop := ad D.L ℝ (J - w343542 α *ᵥ H.y₀) * w343542 α = 0 ∧
  Function.Injective (w871141 α).mulVec ∧ (∀ x y, w871141 α *ᵥ B H.L x y = B D.L (w871141 α *ᵥ x) (w871141 α *ᵥ y)) ∧
    (∀ y, w871141 α *ᵥ B H.L (v337716 H.y₀) y = B D.L (v337716 J) (w871141 α *ᵥ y)) ∧ ∀ v, v ∈ v015092 V ↔ ∃ x, w871141 α *ᵥ x = v
section
variable {V : w508236 D.n} {H H' : w063846} {α : Matrix (Fin D.n) (Fin H.n) ℚ}
theorem w024861 {n m : ℕ} (φ : Matrix (Fin n) (Fin m) ℤ) : w977481 φ = w871141 (φ.map Int.cast) ∧ w041377 φ = w343542 (φ.map Int.cast) :=
  ⟨Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, Matrix.ext fun _ _ => (Rat.cast_intCast _).symm⟩
theorem w993342 {r A} (w513829 : J ∈ w715738 D.L) (P : w290982 D.L J E (r := r) A V) : ∃ H α, w842049 J V H α := by
  obtain ⟨m, L', φ, J', h', ⟨-, z, -⟩, k⟩ := w063280 w513829 P
  rw [(w024861 φ).1] at k
  rw [(w024861 φ).2] at z
  exact ⟨⟨m, L', J', h'⟩, _, z, k⟩
theorem v857391 (inj : Function.Injective (w871141 α).mulVec) : α.rank = H.n :=
  (LinearMap.finrank_range_of_inj (f := α.mulVecLin) fun x y e => w865829 (inj ((w498826 α x).symm.trans
    ((congrArg v083616 e).trans (w498826 α y))))).trans (Module.finrank_fin_fun ℚ)
theorem w168457 (hm : ∀ x y, w871141 α *ᵥ B H.L x y = B D.L (w871141 α *ᵥ x) (w871141 α *ᵥ y)) (x) : α * ad H.L ℚ x = ad D.L ℚ (α *ᵥ x) * α :=
  ext_iff_mulVec.2 fun y => w865829 (by simp only [← mulVec_mulVec, w721392, w498826 α, hm])
theorem w842049.w370625 (e : w842049 J V H α) : LinearMap.range α.mulVecLin = V := by
  refine Submodule.ext fun x => ⟨fun ⟨y, a⟩ => w619814.1 (w021289.1 ((e.2.2.2.2 _).2 ⟨v083616 y, (w498826 α y).symm.trans (congrArg v083616 a)⟩)),
    fun a => w619814.1 (w021289.1 ?_)⟩
  obtain ⟨w, b⟩ := (e.2.2.2.2 _).1 (w021289.2 (w663332 a))
  rw [← b]
  refine w101330.2 fun f => ⟨f ∘ w, funext fun i => ?_⟩
  show ∑ j, α i j * f (w j) = f (∑ j, (α i j : ℂ) * w j)
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => ((congrArg f (Rat.smul_def (α i j) (w j)).symm).trans (f.map_smul _ _)).symm
theorem w842049.w754151 (e : w842049 J V H α) {β : Matrix (Fin H.n) (Fin H'.n) ℚ} {β' : Matrix (Fin H'.n) (Fin H.n) ℚ} (i : H'.v463352 H β) (u : β * β' = 1)
    (v : β' * β = 1) (w : w039537 β H'.y₀ = H.y₀) : w842049 J V H' (α * β) := by
  obtain ⟨z, inj, hm, hj, w510753⟩ := e
  have mm : ∀ {a b c} (s : Matrix (Fin a) (Fin b) ℚ) (t : Matrix (Fin b) (Fin c) ℚ) x, w871141 (s * t) *ᵥ x = w871141 s *ᵥ w871141 t *ᵥ x := fun s t x =>
    (congrArg (· *ᵥ x) (Top.U.w675402 (R := ℂ) s t)).trans (mulVec_mulVec _ _ _).symm
  have o : ∀ {a} x, w871141 (1 : w427199 a ℚ) *ᵥ x = x := fun x => (congrArg (· *ᵥ x) (Top.U.w568596 (R := ℂ))).trans (one_mulVec x)
  have hβ : ∀ x y, w871141 β *ᵥ B H'.L x y = B H.L (w871141 β *ᵥ x) (w871141 β *ᵥ y) := (Top.U.w949582.v508012 ℂ i.2.2.1).w059037
  refine ⟨?_, fun x y k => ?_, fun x y => by rw [mm, mm, mm, hβ, hm], fun y => by rw [mm, mm, hβ, ← w452238, w, hj],
    fun x => (w510753 x).trans ⟨fun ⟨y, k⟩ => ⟨w871141 β' *ᵥ y, by rw [← mm, Matrix.mul_assoc, u, Matrix.mul_one, k]⟩, fun ⟨y, k⟩ => ⟨_, (mm _ _ _).symm.trans k⟩⟩⟩
  · rw [w932100, ← mulVec_mulVec, show w343542 β *ᵥ H'.y₀ = H.y₀ from w, ← Matrix.mul_assoc, z, Matrix.zero_mul]
  · rw [← o x, ← o y, ← v, mm, mm, inj ((mm _ _ _).symm.trans (k.trans (mm _ _ _)))]
end

theorem w582664 (a2 : w810138.F.w410957) (hG : w961495 Φ G) (ln : w013658 Φ) (pj : w785210 Φ) (w592866 : w287672 Φ) : w676976 G := by
  intro D J E ι _ _ h ν 𝔪 ρ R N w123794 U t ⟨s1, s2, w624511, w886459, w407511⟩ l w902116 a i j w774495
  have g := hG.1
  have b₀ := s1.1
  have w513829 := w915505 R.mem.1
  obtain ⟨V, r₀, A₀, P, -, -, -, -, mv, w384715, sp⟩ := w562946 R ln b₀ s1.2.1.1 w407511 a2 l.w942729.2.1 w902116 le_rfl
  obtain ⟨H₀, α₀, e₀⟩ := w993342 w513829 P
  obtain ⟨H, β, β', φ, w674330, -, w514551, w532452, w760360, t1, t2, w450000, -⟩ := w592866 D H₀ (Φ^[2] N) α₀ J ((w428210.1 s1).1.mono (up g N 0 2)) (v857391 e₀.2.1) (w168457 e₀.2.2.1)
    (e₀.w370625 ▸ (pj D _ J E _ _ V P ((w428210.1 s1).1.mono (up g N 0 1)) R.mem.1 R.mem.2.1 ⟨w624511.mono (up g N 0 1), sp⟩).2.2.1)
    (s2.mono (up g N 0 2)) e₀.1
  obtain ⟨z, inj, hm, hj, w510753⟩ := e₀.w754151 w674330 w514551 w532452 w760360
  obtain ⟨w456038, w475049⟩ := w024861 φ
  rw [w450000] at w456038 w475049
  generalize α₀ * β = α at *
  have w353001 : H.y₀ ∈ v202846 H.L H.y₀ := mem_connectedComponentIn H.mem
  have R' : w254209 H H.y₀ E h ν w123794 (ρ ∘ₗ (w871141 α).mulVecLin) := ⟨⟨w353001, R.mem.2.1, l.w942729.1, R.mem.2.2.2⟩,
    fun x y => (congrArg ρ (hm x y)).trans (w904744 R _ _), fun k => w389935 R (x := w871141 α *ᵥ Pi.single k 1) (by
      rw [← w501138, ← w498826]; exact w613819 _), fun x => by have := w751745 R (w871141 α *ᵥ x); rwa [w226551] at this,
    fun x b => inj ((R.inj _ fun σ => (congrArg ρ (w226551 α σ x)).trans (b σ)).trans (mulVec_zero _).symm),
    fun x => (mv _).1 ((w510753 _).2 ⟨x, rfl⟩) (.refl ℂ), fun X b => by
      obtain ⟨x, c, rfl⟩ := w977379 R (l.w942729.2.1 b)
      obtain ⟨x, rfl⟩ := (w510753 x).1 (w384715 x c b)
      exact ⟨x, rfl, fun σ => (w249330.1 c σ).imp_right (congrArg ρ (w226551 α σ x)).symm.trans⟩, fun σ x => by
      have := w898305 R σ (w871141 α *ᵥ S σ x)
      rwa [← hj, w226551, w226551, w474321, w225435] at this⟩
  have sα : w599178 (Φ^[3] N) α := w450000 ▸ t2.map (Int.castRingHom ℚ)
  have w439196 : ∀ k, w399838.w424436.w943200 (Φ^[4] N) ((ρ ∘ₗ (w871141 α).mulVecLin) (Pi.single k 1)) := fun k p q =>
    (w945440 (ρ := ρ) (w871141 α *ᵥ Pi.single k 1) p q).symm ▸ w229536 g (w244288 g b₀ 3) ((Finset.card_fin _).trans_le (s1.2.1.1.trans (up g N 0 3)))
      (fun u => mulVec_single_one (w871141 α) k ▸ w174985 (Rat.castHom ℂ) (sα u k)) fun u => (w407511 u).mono (up g N 0 3) p q
  obtain ⟨V', r, A, P', p1, p2, w042049, ⟨σ₀, w182631⟩, w998745, -, w609610⟩ :=
    w562946 R' ln (w244288 g b₀ 4) (t1.2.1.1.trans (up g N 3 4)) w439196 a2 le_rfl w902116 (up g N 0 4)
  obtain rfl : V' = ⊤ := eq_top_iff.2 fun x _ => w619814.1 (w021289.1 ((w998745 _).2 fun σ => R'.ran _))
  obtain ⟨q, q0, hq⟩ := v455516 P' (φ := φ) (w456038 ▸ inj) (w456038 ▸ hm)
  rw [w475049] at hq
  have im := w865828 w513829 H.mem (Φ := w343542 α) (fun x y e => w369817 (inj ((w452238 α x).symm.trans ((congrArg v337716 e).trans (w452238 α y)))))
    (Top.U.w949582.v508012 ℝ (w168457 hm)) z (Rat.cast_pos.2 q0) (hq.trans (Rat.cast_smul_eq_qsmul ℝ _ _).symm) (V := w398963 V) fun x =>
    ⟨fun b => ((w510753 _).1 (w021289.2 b)).elim fun w e => (v029958 (x := w) (inj (by rw [← w226551, e, w434389]))).imp fun y f =>
      w369817 ((w452238 α y).trans (by rw [f, e])), fun ⟨y, e⟩ => w021289.1 ((w510753 _).2 ⟨v337716 y, (w452238 α y).symm.trans (congrArg v337716 e)⟩)⟩
  have w352859 := w959608 (hG.v858917 N 3) t1
  have w392112 := w624511.mono (hG.v858917 N 0)
  have w731930 : ∀ (ω : w427199 D.n ℚ) (ω' : w427199 H.n ℚ) (f : ℂ), (∀ x, ρ (w871141 ω *ᵥ x) = f • ρ x) →
      (∀ x, ρ (w871141 α *ᵥ w871141 ω' *ᵥ x) = f • ρ (w871141 α *ᵥ x)) → ω * α = α * ω' := fun ω ω' f b c =>
    ext_iff_mulVec.2 fun v => w865829 (w729313 R fun σ => by simp only [← mulVec_mulVec, w498826, w226551, b, c])
  have qs : ∀ {k} (q : ℚ) (x : w295602 k ℂ), w871141 (q • 1 : w427199 k ℚ) *ᵥ x = (q : ℂ) • x := fun q => w315510 (f := mulVecLin _)
    (g := (q : ℂ) • .id) fun v => (w498826 _ v).symm.trans (by rw [smul_mulVec, one_mulVec]; exact funext fun _ => Rat.cast_mul _ _)
  refine ⟨H, α, J - w039537 α H.y₀, H.y₀, ⟨⟨⟨⟨fun (b : H.y₀ = 0) => w182631 (funext fun k => ?_), (Top.U.w598852 P' H.mem).2⟩,
    v857391 inj, fun x => ⟨w168457 hm x, by rw [← w506176, mulVec_mulVec]; erw [z]; exact zero_mulVec _⟩⟩,
    (Set.image_congr fun y _ => ?_).trans (im.trans (w384157 R l a i j mv P.gen.1.1 fun v b => ?_)), ⟨fun ω b => ?_, fun ω b => ?_⟩,
    q, q0, Matrix.ext fun u v => Rat.cast_injective (α := ℝ) ?_⟩, w352859, w399838.w424436.w943200.mono (hG.v858917 N 3) sα,
    w734571.mono (R := Φ (Φ^[4] N)) (hG.v858917 N 5) fun u => w639463 g (w244288 g b₀ 4) (s2.mono (up g N 0 4) u) (w931953 g (w244288 g b₀ 3) ((Fintype.card_fin _).trans_le t1.2.1.1)
      (w399838.w424436.w943200.map (Rat.castHom ℝ) sα) (w428210.1 t1).2 u)⟩, add_sub_cancel _ _, ?_,
    ⟨w352859, H.y₀, w353001, E, r, A, P', R.mem.2.1, p1, p2, w042049, w392112, fun u => (w609610 u).imp (.mono (hG.v858917 N 5)) (.mono (hG.v858917 N 5))⟩, R',
    w352859, (w428210.1 w352859).2, w392112, w886459.trans (hG.v858917 N 0), fun k => (w439196 k).mono (hG.v858917 N 4)⟩
  · refine w333080 (x := S σ₀ (P'.e k)) ?_ (w699584 ((w881442 P').e0 k))
    rw [← w375690, show v337716 H.y₀ = 0 from congrArg v337716 b]; simp
  · rw [mulVec_sub, add_sub, add_sub, add_comm]; rfl
  · obtain ⟨x, rfl⟩ := (w510753 v).1 b
    exact (w510753 _).2 ⟨_, hj x⟩
  · obtain ⟨f, c, d, e⟩ := w811852 R b
    exact (w267705 R' a2 c d).imp fun ω' g => ⟨g.1, w731930 ω ω' f e g.2⟩
  · obtain ⟨f, c, d, e⟩ := w811852 R' b
    exact (w267705 R a2 c d).imp fun ω' g => ⟨g.1, w731930 ω' ω f g.2 e⟩
  · simpa [mul_apply, w825663, w343542, Rat.smul_def] using congrFun (congrFun hq u) v
  · obtain ⟨ω, b, nb⟩ := w774495
    obtain ⟨f, c, d, e⟩ := w811852 R b
    obtain ⟨v, w573381⟩ := w316633 R'
    refine (w267705 R' a2 c d).imp fun ω' g => ⟨g.1, fun q u => nb q (ext_iff_mulVec.2 fun w => w865829 (w729313 R fun σ => ?_))⟩
    have := g.2 (v083616 v)
    rw [u, qs, map_smul] at this
    rw [w498826, w498826, w226551, w226551, e, qs, map_smul, smul_left_injective ℂ w573381 this]

end w581521.LT.A
