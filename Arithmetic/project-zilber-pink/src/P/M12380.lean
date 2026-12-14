import P.M34963
import P.M72879
import P.M02029

set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w786757
open Matrix w581521.L w581521.w476069 w581521.LT.A Module Submodule
open w692049 (w555103)
variable {n l : ℕ} {L : w148367 n} {Z Z' Z'' : w508236 n} {W : Submodule ℂ (w295602 n ℂ)}
theorem w264470 (h : ∀ a ∈ Z, v337716 (w729349 a) ∈ W) : v015092 Z ≤ W := span_le.2 (by
  rintro _ ⟨a, m, rfl⟩
  exact (congrArg (· ∈ W) (funext fun i => Complex.ofReal_ratCast (a i))).mp (h a m))
theorem w088918 {a : w295602 n ℚ} : v337716 (w729349 a) ∈ v015092 Z ↔ a ∈ Z := w021289.trans w619814
theorem w142464 (a b : w295602 n ℚ) : v337716 (w729349 (ad L ℚ a *ᵥ b)) = B L (v337716 (w729349 a)) (v337716 (w729349 b)) := by rw [← w412362, w442634]
theorem w992351 (h : ∀ a ∈ Z, ∀ b ∈ Z', ad L ℚ a *ᵥ b ∈ Z'') : ∀ a ∈ v015092 Z, ∀ b ∈ v015092 Z', B L a b ∈ v015092 Z'' := fun _ m =>
  w413617.1 (w264470 (W := v159054 L (v015092 Z') (v015092 Z'')) (fun a u => w413617.2 fun _ v => w264470 (W := (v015092 Z'').comap (B L _))
    (fun b w => show B L _ _ ∈ _ from w142464 (L := L) a b ▸ w088918.2 (h a u b w)) v) m)
theorem w833006 : finrank ℂ (v015092 Z) = finrank ℚ Z := by
  have b := finBasis ℚ Z
  have i : LinearIndependent ℂ fun k => algebraMap ℚ ℂ ∘ (b k).1 :=
    linearIndependent_algebraMap_comp_iff.2 (b.linearIndependent.map' Z.subtype Z.ker_subtype)
  rw [show v015092 Z = span ℂ (Set.range fun k => algebraMap ℚ ℂ ∘ (b k).1) from le_antisymm (span_le.2 ?_)
    (span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨_, (b k).2, rfl⟩)), finrank_span_eq_card i, Fintype.card_fin]
  rintro _ ⟨a, m, rfl⟩
  exact (b.span_eq.ge.trans ((span_le (p := ((span ℂ (Set.range fun k => algebraMap ℚ ℂ ∘ (b k).1)).restrictScalars ℚ).comap
    ((Algebra.linearMap ℚ ℂ).compLeft _ ∘ₗ Z.subtype))).2 (by rintro _ ⟨k, rfl⟩; exact subset_span ⟨k, rfl⟩))) (mem_top (x := ⟨a, m⟩))
section
variable {H : w555103 n l} {s op m ν h} (r : w929075 H s op m ν h)
variable (s op h) in
def w002935 : s ⊕ s ⊕ s → w295602 n ℂ := Sum.elim (h ·) (Sum.elim (w779527 ·) (w779527 <| op ·))
theorem w596169 (k : ∀ i, w002935 s op h i ∈ W) : span ℂ (Set.range (w002935 s op h)) ≤ W := span_le.2 (Set.range_subset_iff.2 k)
theorem w836718 {x y} (e : x = y) (m : y ∈ W) : x ∈ W := e ▸ m
theorem w639038 (σ : w509195) (a : Fin n) : S σ (w779527 a) = w779527 a :=
  funext fun i => (Pi.apply_single (fun _ => σ) (fun _ => map_zero σ) _ _ _).trans (by rw [map_one])
theorem w335893 {a o} (e : H.wt a ≠ 0) : v599770 H o (w779527 a) = 0 := by
  rw [w951696, w689330]
  exact Int.cast_eq_zero.2 (by_contra fun z => e (add_eq_right.1 (H.w779923 _ _ _ z).symm))
include r
theorem w929075.v777704 : LinearIndependent ℂ (w002935 s op h) := by
  have c := fun o : s => r.w255345 o (r.w022064 o o.2)
  have d : ∀ o o' : s, op o ≠ o' := fun o o' e => by
    have := e ▸ (c o).w367541
    by_cases f : o'.1 = o
    · rw [f, (c o).two] at this; omega
    · rw [r.v580090 o'.2 o.2 f] at this; omega
  refine .of_pairwise_dual_eq_zero_one _ (Sum.elim ((2 : ℂ)⁻¹ • v599770 H ·) (Sum.elim (fun o => .proj o.1) fun o => .proj (op o))) ?_ ?_
  · rintro (o | o | o) (o' | o' | o') e
    · exact mul_eq_zero_of_right (2 : ℂ)⁻¹ (((r.co _).2 _).trans (Int.cast_eq_zero.2 (r.v580090 o.2 o'.2 fun f => e (by rw [Subtype.ext f]))))
    · exact mul_eq_zero_of_right (2 : ℂ)⁻¹ (w335893 (r.w022064 _ o'.2))
    · exact mul_eq_zero_of_right (2 : ℂ)⁻¹ (w335893 (c o').v314753)
    · exact (r.co _).1 _ (r.w022064 _ o.2)
    · exact Pi.single_eq_of_ne (fun f => e (by rw [Subtype.ext f])) _
    · exact Pi.single_eq_of_ne (d o' o).symm _
    · exact (r.co _).1 _ (c o).v314753
    · exact Pi.single_eq_of_ne (d o o') _
    · exact Pi.single_eq_of_ne (fun f => e (by
        rw [Subtype.ext (H.one _ _ (add_right_cancel ((f ▸ (c o).w224517).trans (c o').w224517.symm)) (r.w022064 _ o.2))])) _
  · rintro (o | o | o)
    · exact (congrArg ((2 : ℂ)⁻¹ * ·) ((r.co _).2 _)).trans (by rw [(c o).two]; norm_num)
    all_goals exact Pi.single_eq_same _ _
theorem w929075.w831843 {x} (u : x ∈ w757551 H) : ∀ y ∈ span ℂ (Set.range (w002935 s op h)), B H.L x y ∈ span ℂ (Set.range (w002935 s op h)) :=
  fun _ v => mem_comap.1 (w596169 (by
    rintro (o | o | o)
    · exact mem_comap.2 (w836718 (w071410 r.σ u (r.co _).1) (zero_mem _))
    · exact mem_comap.2 (w836718 (w440546 u _) (smul_mem _ _ (subset_span ⟨.inr (.inl o), rfl⟩)))
    · exact mem_comap.2 (w836718 (w440546 u _) (smul_mem _ _ (subset_span ⟨.inr (.inr o), rfl⟩)))) v)
theorem w929075.v121055 : Lie.Sub H.L (span ℂ (Set.range (w002935 s op h))) := fun _ u => w413617.1 (w596169 (by
  have k : ∀ (o : s) (a : Fin n), a = o ∨ a = op o → w779527 a ∈ span ℂ (Set.range (w002935 s op h)) →
      w779527 a ∈ v159054 H.L (span ℂ (Set.range (w002935 s op h))) (span ℂ (Set.range (w002935 s op h))) := fun o a e v =>
    w413617.2 fun _ w => mem_comap.1 (w596169 (by
      have g := smul_mem _ ((m o : ℂ) / 2) (subset_span (R := ℂ) (s := Set.range (w002935 s op h)) ⟨.inl o, rfl⟩)
      have z : ∀ {y}, y = 0 → y ∈ span ℂ (Set.range (w002935 s op h)) := fun y => y ▸ zero_mem _
      rintro (o' | o' | o')
      · exact (congrArg (· ∈ _) (v365672 _ _)).mpr (neg_mem (r.w831843 (r.co _).1 _ v))
      all_goals
        by_cases f : o.1 = o'
        swap
        · first | exact z (r.w303567 o.2 o'.2 f e).2.1 | exact z (r.w303567 o.2 o'.2 f e).2.2
        obtain rfl := Subtype.ext f
        rcases e with rfl | rfl <;> first
          | exact z (w346350 _)
          | exact (congrArg (· ∈ _) (r.w160708 o.2)).mpr g
          | exact (congrArg (· ∈ _) ((v365672 _ _).trans (congrArg (-·) (r.w160708 o.2)))).mpr (neg_mem g)) w)
  rintro (o | o | o)
  exacts [w413617.2 (r.w831843 (r.co _).1), k o _ (.inl rfl) (subset_span ⟨.inr (.inl o), rfl⟩),
    k o _ (.inr rfl) (subset_span ⟨.inr (.inr o), rfl⟩)]) u)
theorem w929075.v857391 : finrank ℂ (span ℂ (Set.range (w002935 s op h))) = 3 * finrank ℂ ↥(span ℂ (Set.range (w002935 s op h)) ⊓ w757551 H) := by
  obtain ⟨π, p1, p0⟩ : ∃ π : w295602 n ℂ →ₗ[ℂ] w295602 n ℂ, (∀ x ∈ w757551 H, π x = x) ∧ ∀ a, H.wt a ≠ 0 → π (w779527 a) = 0 :=
    ⟨(diagonal fun i => if H.wt i = 0 then (1 : ℂ) else 0).mulVecLin, fun x u => funext fun i => by
      rw [mulVecLin_apply, mulVec_diagonal]
      split_ifs with e
      exacts [one_mul _, (zero_mul _).trans (u i e).symm], fun a e => by
      rw [mulVecLin_apply, diagonal_mulVec_single, if_neg e, zero_mul, Pi.single_zero]⟩
  rw [show span ℂ (Set.range (w002935 s op h)) ⊓ w757551 H = span ℂ (Set.range (w002935 s op h ∘ .inl)) from le_antisymm
    (fun x u => (congrArg (· ∈ _) (p1 x (mem_inf.1 u).2)).mp (mem_comap.1 (w596169 ?_ (mem_inf.1 u).1))) (span_le.2 (by
      rintro _ ⟨o, rfl⟩; exact ⟨subset_span ⟨_, rfl⟩, (r.co _).1⟩)), finrank_span_eq_card r.v777704,
    finrank_span_eq_card (r.v777704.comp _ Sum.inl_injective), Fintype.card_sum, Fintype.card_sum]
  · omega
  rintro (o | o | o)
  · exact mem_comap.2 (w836718 (p1 _ (r.co _).1) (subset_span ⟨o, rfl⟩))
  · exact mem_comap.2 (w836718 (p0 _ (r.w022064 _ o.2)) (zero_mem _))
  · exact mem_comap.2 (w836718 (p0 _ (r.w255345 _ (r.w022064 _ o.2)).v314753) (zero_mem _))
end
theorem w200720 (a2 : w810138.F.w410957) : w730203 := fun D 𝔱 l H P s op m ν h w737203 M r w w597550 w557745 => by
  have u := (isUnit_iff_isUnit_det _).1 M.un
  have pi : ∀ x, P *ᵥ P⁻¹ *ᵥ x = x := fun x => by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
  have inj : Function.Injective P.mulVecLin := mulVec_injective_iff_isUnit.2 M.un
  have w059037 : ∀ x y, B D.L (P *ᵥ x) (P *ᵥ y) = P *ᵥ B H.L x y := fun x y => by rw [w532108, w532108, mulVec_mulVec, mulVec_mulVec, M.hm]
  have sg : ∀ (σ : w509195) a, (P⁻¹ * P.map σ) a w737203 ≠ 0 → S σ (P *ᵥ w779527 w737203) = (P⁻¹ * P.map σ) a w737203 • P *ᵥ w779527 a := fun σ a e => by
    rw [← mulVec_smul, ← (M.sj σ).v345744 e ((M.sj σ).w312908 e w), ← mulVec_mulVec, pi, w768181, w639038]
  obtain ⟨V, hV⟩ : ∃ V, V = (span ℂ (Set.range (w002935 s op h))).map P.mulVecLin := ⟨_, rfl⟩
  have sub : Lie.Sub D.L V := by
    rw [hV]
    rintro _ ⟨x, a, rfl⟩ _ ⟨y, b, rfl⟩
    exact ⟨_, r.v121055 x a y b, (w059037 x y).symm⟩
  have w831843 : ∀ x ∈ v015092 𝔱, ∀ y ∈ V, B D.L x y ∈ V := fun x a => by
    rw [hV, ← pi x]
    rintro _ ⟨y, b, rfl⟩
    exact ⟨_, r.w831843 ((M.w133764 _).1 ((pi x).symm ▸ a)) y b, (w059037 _ y).symm⟩
  have v0 : P *ᵥ w779527 w737203 ≠ 0 := fun z => w597550 (by rw [z, map_zero])
  have mem : ∀ σ, S σ (P *ᵥ w779527 w737203) ∈ V := fun σ => by
    obtain ⟨a, e⟩ : ∃ a, (P⁻¹ * P.map σ) a w737203 ≠ 0 := by
      by_contra! z
      refine w699584 (σ := σ) v0 ?_
      rw [w768181, w639038, ← pi (_ *ᵥ _), mulVec_mulVec _ P⁻¹, mulVec_single_one, show (P⁻¹ * P.map σ).col w737203 = 0 from funext z, mulVec_zero]
    rw [sg σ a e, hV]
    obtain ⟨o, k, rfl | rfl⟩ := (w557745 a).2 ⟨σ, e⟩
    exacts [smul_mem _ _ ⟨_, subset_span ⟨.inr (.inl ⟨_, k⟩), rfl⟩, rfl⟩, smul_mem _ _ ⟨_, subset_span ⟨.inr (.inr ⟨_, k⟩), rfl⟩, rfl⟩]
  have min : ∀ W, Lie.Sub D.L W → (∀ σ, S σ (P *ᵥ w779527 w737203) ∈ W) → V ≤ W := fun W a b => by
    have k : ∀ o ∈ s, ∀ c, c = o ∨ c = op o → P *ᵥ w779527 c ∈ W := fun o i c e =>
      let ⟨σ, f⟩ := (w557745 c).1 ⟨o, i, e⟩; (W.smul_mem_iff f).1 (sg σ c f ▸ b σ)
    rw [hV, map_le_iff_le_comap, span_le]
    rintro _ ⟨o | o | o, rfl⟩
    · refine (W.smul_mem_iff (r.v674970 o.2)).1 ((congrArg (· ∈ W) ?_).mp (a _ (k _ o.2 _ (.inl rfl)) _ (k _ o.2 _ (.inr rfl))))
      exact (w059037 _ _).trans (by rw [r.w160708 o.2, mulVec_smul]; rfl)
    exacts [k _ o.2 _ (.inl rfl), k _ o.2 _ (.inr rfl)]
  obtain ⟨T, hT⟩ := w566004 a2 fun σ => min (V.comap (S σ)) (w176082 sub σ) fun ρ => mem (ρ.trans σ)
  have w253539 : v337716 D.y₀ ∈ v015092 𝔱 := w021289.2 M.w641148.1.2.2
  have le : ∀ Z, D.Sub Z → P *ᵥ w779527 w737203 ∈ v015092 Z → T ≤ Z := fun Z a b x c =>
    w088918.1 (min _ (w992351 a) (fun σ => w259228 σ _ b) (hT ▸ w088918.2 c))
  have im : ∀ Z (W : Submodule ℂ _), P *ᵥ w779527 w737203 ∈ v015092 Z → (∀ x ∈ Z, v337716 (ad D.L ℝ D.y₀ *ᵥ w729349 x) ∈ W) → P *ᵥ w779527 w737203 ∈ W := fun Z W a b => by
    have c : B D.L (v337716 D.y₀) (P *ᵥ w779527 w737203) ∈ W := w264470 (W := W.comap (B D.L _)) (fun x i => show B D.L _ _ ∈ W from w442634 (L := D.L) _ _ ▸ b x i) a
    rw [← pi (v337716 D.y₀), w059037, w440546 ((M.w133764 _).1 ((pi _).symm ▸ w253539)), mulVec_smul] at c w597550
    exact (W.smul_mem_iff (left_ne_zero_of_smul w597550)).1 c
  have n1 : ∀ x ∈ T, ad D.L ℝ D.y₀ *ᵥ w729349 x ∈ w398963 T := fun x a => w021289.1 (by rw [w442634, hT]; exact w831843 _ w253539 _ (hT ▸ w088918.2 a))
  refine ⟨T, ⟨⟨⟨M.w641148.1.1, fun x a y b => w088918.1 (by rw [w142464, hT]; exact sub _ (hT ▸ w088918.2 a) _ (hT ▸ w088918.2 b)), n1⟩,
    fun Z a b => le Z a (im T _ (hT ▸ mem (.refl ℂ)) fun x i => w021289.2 (b ⟨n1 x i, _, rfl⟩))⟩,
    fun x a y b => w088918.1 (by rw [w142464, hT]; exact w831843 _ (w088918.2 a) _ (hT ▸ w088918.2 b)), ?_, ?_⟩, ?_⟩
  · rw [← w833006, ← w833006, w227722, hT, show v015092 𝔱 = (w757551 H).map P.mulVecLin from Submodule.ext fun x =>
      ⟨fun a => ⟨_, (M.w133764 _).1 ((pi x).symm ▸ a), pi x⟩, fun ⟨y, a, b⟩ => b ▸ (M.w133764 y).2 a⟩, hV, ← Submodule.map_inf _ inj,
      ← (equivMapOfInjective _ inj _).finrank_eq, ← (equivMapOfInjective _ inj _).finrank_eq, r.v857391]
  · obtain ⟨Z, z, y, a, b⟩ : ∃ Z, w933418.w014786 D.y₀ 𝔱 Z ∧ ∃ y ∈ w398963 Z, (P⁻¹ *ᵥ v337716 y) w737203 ≠ 0 := by
      by_contra! z
      have := im ⊤ (LinearMap.ker (LinearMap.proj w737203 ∘ₗ P⁻¹.mulVecLin)) (w101330.2 fun _ => trivial) fun x _ =>
        M.w641148.2.2.trans (iSup₂_le (a := ((LinearMap.ker (LinearMap.proj w737203 ∘ₗ P⁻¹.mulVecLin)).restrictScalars ℝ).comap
          ((Algebra.linearMap ℝ ℂ).compLeft _)) z) ⟨_, rfl⟩
      replace this : (P⁻¹ *ᵥ P *ᵥ w779527 w737203) w737203 = 0 := this
      rw [mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec] at this
      simp at this
    exact fun x c => z.2.2.2 x (le Z z.1.1.2.1 (w273013 M.σ (W := (v015092 Z).comap P.mulVecLin) (fun g i v j =>
      show P *ᵥ _ ∈ v015092 Z from w059037 g v ▸ w992351 z.2.1 _ ((M.w133764 g).2 i) _ j) (show P *ᵥ _ ∈ v015092 Z from (pi _).symm ▸ w021289.2 a) b w) c)
  rw [hT, hV, map_span]
  refine congrArg _ (Set.ext fun v => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨o | o | o, rfl⟩, rfl⟩
    exacts [⟨_, o.2, .inl rfl⟩, ⟨_, o.2, .inr (.inl rfl)⟩, ⟨_, o.2, .inr (.inr rfl)⟩]
  · rintro ⟨o, k, rfl | rfl | rfl⟩
    exacts [⟨_, ⟨.inl ⟨o, k⟩, rfl⟩, rfl⟩, ⟨_, ⟨.inr (.inl ⟨o, k⟩), rfl⟩, rfl⟩, ⟨_, ⟨.inr (.inr ⟨o, k⟩), rfl⟩, rfl⟩]

end w581521.w556393.w786757
