import P.M12487
import P.M31985
import P.M64687
import P.M41451
set_option autoImplicit false
noncomputable section
namespace w228282.w642562.G
open Matrix Complex w810138 Filter Topology
open w810138.w468798 (w154094 w919917)
open w810138.w527224 (w488775 w385141 w889322 w416691 w411305 w678029 w869456 w387423 w419497 v481252 w046834 v968609)
open w810138.w527224.G hiding v482476 v537254
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def w622898 (𝔪 : Lie (g + r)) : Lie ((g + g) + (r + r)) := w249103 (fun Y => w582664 false true Y = 0 ∧ w582664 true false Y = 0 ∧
    w582664 true true Y ∈ 𝔪) ⟨rfl, rfl, zero_mem _⟩
  (fun a b h k => by
    simp only [w872051, h.1, h.2.1, k.1, k.2.1, add_zero, true_and]; exact add_mem h.2.2 k.2.2)
  (fun c a h => by simp only [w501486, h.1, h.2.1, smul_zero, true_and]; exact 𝔪.smul_mem c h.2.2)
  fun a b h k => by
    simp only [w403713, w759329, h.1, h.2.1, k.1, k.2.1, mul_zero, zero_mul, add_zero, zero_add, sub_self, true_and]
    exact w922871 h.2.2 k.2.2
theorem w565087 {𝔪 : Lie (g + r)} {Y} (h : Y ∈ w228282.v015092 (w622898 𝔪)) : w582664 true true Y ∈ w228282.v015092 𝔪 :=
  w971400.2 fun l => (w971400.1 h l).2.2
def w066048 (r : ℕ) (𝔪 : Lie g) : Lie (g + r) := w249103 (fun A => (∃ c, w642604 c A) ∧ w769232 A ∈ 𝔪) ⟨⟨0, w463813⟩, zero_mem _⟩
  (fun _ _ h k => ⟨add_mem (S := Lie _) (s := v477196 g r) h.1 k.1, add_mem h.2 k.2⟩)
  (fun c _ h => ⟨(v477196 g r).smul_mem c h.1, 𝔪.smul_mem c h.2⟩)
  fun _ _ ⟨⟨_, a⟩, h⟩ ⟨⟨_, b⟩, k⟩ => ⟨⟨_, a.w059037 b⟩, by rw [w392626, w987482 a b, w987482 b a]; exact w922871 h k⟩
theorem w966932 {𝔪 : Lie g} {Y : v460876 (g + r) ℂ} {X : v460876 g ℝ} (h : Y ∈ w228282.v015092 (w066048 r 𝔪)) (e : w769232 Y = v708981 X) : X ∈ w398963 𝔪 :=
  (w085446 (U := 𝔪.toSubmodule)).1 (e ▸ w713244.2 fun l => (w971400.1 h l).2)
theorem w976639 {G : ℕ} {α : v460876 G ℚ} (d : IsUnit α.det) {a b : Lie G} (h : w810138.w773707 α a b) : w810138.w773707 α⁻¹ b a := fun A => by
  rw [h, nonsing_inv_nonsing_inv _ d, ← mul_assoc, ← mul_assoc, mul_nonsing_inv _ d, one_mul, mul_assoc,
    mul_nonsing_inv _ d, mul_one]
theorem w318180 : w886607 (w941953 r) := fun S hS => by
  induction hS using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact isSymm_zero
  | add x y _ _ a b => exact a.add b
  | smul c x _ a => exact a.smul c
namespace w196953
variable (F : w196953) {T : w300491 (g + r)} {𝔲 : Sub r}
include F
theorem w314679 (w245487 : w209466) (g r : ℕ) {c : ℝ} (hc : 0 < c) : ∃ e : ℕ, ∀ (a : Bool → w300491 (g + r)) (N : ℕ), (∀ j, w869835 c (a j)) →
    w117227 (w902915 ⊥ (v381367 a)) N → ∃ 𝔮, w117227 𝔮 ((N + 2) ^ e) ∧ w228282.v804134 (a true) ≤ 𝔮 ∧ 𝔮 ≤ w902915 ⊥ (a true) ∧
      ∀ T : Bool → w300491 (g + r), (∀ j, T j ∈ w982834 g r) → w228282.w668408 (w902915 ⊥ (v381367 a)) (v381367 T) → w779923 (T true) ∈ w228282.v015092 (w228282.v804134 (a true)) := by
  obtain ⟨e, w245487⟩ := w245487 (g + g) (r + r) c hc
  refine ⟨e, fun a N ha sz => ?_⟩
  obtain ⟨m, gb⟩ := F.w750750 fun j => (ha j).1
  have ad := F.w532563 m w643279
  obtain ⟨h, _, h1, h2, -⟩ := w245487 _ _ N (((F.w021248 g r g r).1 _ _).2.1 c (ha false) (ha true)) ad sz
  have w747348 : w779923 (v381367 a) ∈ w228282.v015092 (w622898 (w228282.v804134 (a true))) := w971400.2 fun l => by
    rw [gb, w212386 _ (map_zero l)]
    exact ⟨w071019 _ _ _, w071019 _ _ _, by rw [w071019, if_pos rfl]; exact w971400.1 (F.w958473 (ha true).1).2.2 l⟩
  have w583709 : w240665 ⊥ (v381367 a) ≤ w622898 (w228282.v804134 (a true)) := sup_le (F.w731507 m w747348) (w163321 _)
  let 𝔮 : Lie (g + r) := w249103 (fun A => ∃ Y ∈ w902915 ⊥ (v381367 a) ⊓ w622898 ⊤, w582664 true true Y = A) ⟨0, zero_mem _, rfl⟩
    (by rintro _ _ ⟨Y, h, rfl⟩ ⟨Z, k, rfl⟩; exact ⟨_, add_mem h k, rfl⟩)
    (by rintro c _ ⟨Y, h, rfl⟩; exact ⟨_, LieSubalgebra.smul_mem _ c h, rfl⟩) (by
      rintro _ _ ⟨Y, h, rfl⟩ ⟨Z, k, rfl⟩
      exact ⟨_, w922871 h k, by rw [w403713, w759329, w759329, h.2.1, k.2.1]; simp⟩)
  have w087246 : ∀ Y ∈ w902915 ⊥ (v381367 a), w582664 true true Y ∈ 𝔮 := fun Y hY => by
    obtain ⟨w223984, y2⟩ := w765809.1 hY
    obtain ⟨d, y2⟩ := w294847.1 y2
    refine ⟨v388347 fun j => w582664 j j Y, ⟨w765809.2 ⟨fun b hb => ?_, w294847.2 ⟨d, w414830 y2.w582664⟩⟩, w071019 _ _ _, w071019 _ _ _,
      trivial⟩, w071019 _ _ _⟩
    obtain ⟨w456038, w475049, -⟩ := w583709 hb
    obtain ⟨w303567, w824431, -⟩ := w583709 (w223984 b hb)
    refine (congrArg (· ∈ w240665 ⊥ (v381367 a)) (w585479 fun s t => ?_)).mpr (w223984 b hb)
    rw [w403713, w796968, w670100]
    cases s <;> cases t
    · rw [w403713, w759329, w759329, w456038, w475049]; simp
    · rw [w456038, w303567]; simp
    · rw [w475049, w824431]; simp
    · rw [w403713, w759329, w759329, w456038, w475049]; simp
  refine ⟨𝔮, ⟨1, w893815, ?_⟩, F.w731507 (ha true).1 (w971400.2 fun l => ?_), ?_, fun T hT k => ?_⟩
  · rintro _ ⟨Y, hY, rfl⟩
    have w223984 : Y ∈ Submodule.span ℚ (Set.range fun k => v886128 (h k)) := w230034 (K := ℂ) (Submodule.span_le.2
      (by rintro _ ⟨k, rfl⟩; exact w756336 (Submodule.subset_span ⟨k, rfl⟩)) (h2.le (w382815 hY.1)))
    refine (Submodule.mem_comap (f := w264941 true true)).1 (Submodule.span_le.2 ?_ w223984)
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨w087246 _ (w230034 (K := ℂ) (U := (w902915 ⊥ (v381367 a)).toSubmodule)
      (h2.ge (Submodule.subset_span ⟨k, rfl⟩))), w582664 true true (h k), fun i j => by exact_mod_cast (h1 k _ _).1,
      (w903492 _).symm⟩
  · have := w087246 _ (w971400.1 ad.2.2 l)
    rwa [gb, w212386 _ (map_zero l), w071019, if_pos rfl] at this
  · rintro _ ⟨Y, hY, rfl⟩
    have := w565087 (w121806 w583709 (F.w860246 m w643279 (w382815 hY.1)))
    rw [gb, w403713, w796968, w670100] at this
    exact F.w668955 (ha true).1 w643279 (w294847.2 ((w294847.1 (w765809.1 hY.1).2).imp fun _ h => h.w582664 true))
      (w121806 (le_sup_left.trans (F.w625678 (ha true).1 w643279)) this)
  · have := w565087 (F.v202846 m k w747348)
    rwa [(F.w750750 hT).2, w071019, if_pos rfl] at this
theorem w455082 (w285968 : w129794) (h : T ∈ w982834 g r) (u : w886607 𝔲) : w240665 𝔲 T ≤ w066048 r (w810138.v804134 (v918804 T)) :=
  sup_le (F.w731507 h (w971400.2 fun l => ⟨⟨_, (F.w945403 h).w222759 l⟩, by
    change (w769232 (w779923 T)).map l ∈ _
    rw [F.w719554 h]
    exact w713244.1 ((w085446 (U := (w810138.v804134 (v918804 T)).toSubmodule)).2 ((w285968 g).2.2.2.2 _ h.2).1.2.2) l⟩)) fun x hx =>
    ⟨w294847.1 ((F.w676723 h u).2.1 x ((le_sup_right : v482476 g 𝔲 ≤ w240665 𝔲 T) hx)), by
      obtain ⟨S, -, rfl⟩ := ((F.m1 g r).2.2.1 𝔲 x).1 hx
      rw [F.w913491]; exact zero_mem _⟩
theorem w797543 (w285968 : w129794) (h : T ∈ w982834 g r) (u : w886607 𝔲) {A} (hA : A ∈ w902915 𝔲 T) : w769232 A ∈ (w810138.v804134 (v918804 T)).normalizer := by
  obtain ⟨c, hc⟩ := w294847.1 (w765809.1 hA).2
  refine w225675 w285968 h.2 (w966932 (w121806 (F.w455082 w285968 h u) (F.w860246 h u (w382815 hA))) ?_)
  rw [w392626, w987482 hc.w292559 (F.w945403 h), w987482 (F.w945403 h) hc.w292559, F.w719554 h, w199307, w203413, w203413, w787072]; rfl
theorem w244611 (t : ℚ) (a a' : v460876 g ℚ) (v v' : w228282.w772616 g r ℚ) (S S' : w599178 r ℚ) :
    v602622 0 a v S + t • v602622 0 a' v' S' = v602622 0 (a + t • a') (v + t • v') (S + t • S') := by
  simpa only [mul_zero, add_zero] using ((F.m1 g r).1 ℚ 0 0 t a a' v v' S S').1
theorem w108492 {c c' : ℚ} {a a' : v460876 g ℚ} {v v' : w228282.w772616 g r ℚ} {S S' : w599178 r ℚ} (h : v602622 c a v S = v602622 c' a' v' S') :
    a = a' ∧ v = v' ∧ S = S' := (((F.m1 g r).1 ℚ c c' 0 a a' v v' S S').2.1.1 h).2
theorem w622517 (h : T ∈ w982834 g r) : ∃ w ∈ w228282.v804134 T, w642604 (-1) w ∧ w769232 w = 0 ∧ ∃ v, ∀ (b : w228282.w772616 g r ℚ) S,
    v602622 0 0 b S * w - w * v602622 0 0 b S = v602622 0 0 b (w601501 b v + (2 : ℚ) • S) := by
  obtain ⟨w, w579066, w247127, w187560⟩ := F.w100141 h
  obtain ⟨v, S', -, -, e⟩ := F.w082227 w247127
  refine ⟨w, w579066, w247127, w187560, v, fun b S => ?_⟩
  rw [e, w187560, F.w474558 _ _ _ _ _ _ w770359 w770359]
  simp
theorem w557232 (h : T ∈ w982834 g r) {b : w228282.w772616 g r ℚ} {S} (k : v602622 0 0 b S ∈ w902915 𝔲 T) : ∃ S', v602622 0 0 b S' ∈ w240665 𝔲 T := by
  obtain ⟨w, w579066, -, -, v, e⟩ := F.w622517 h
  exact ⟨_, e b S ▸ (w765809.1 k).1 w ((le_sup_left : w228282.v804134 T ≤ w240665 𝔲 T) w579066)⟩
theorem w566400 (h : T ∈ w982834 g r) {b : w228282.w772616 g r ℚ} {S} (k : v602622 0 0 b S ∈ w240665 (w941953 r) T) :
    v602622 0 0 b 0 ∈ w240665 (w941953 r) T := by
  obtain ⟨c, hc⟩ := w294847.1 ((F.w676723 h w318180).2.1 _ k)
  obtain ⟨v, S', -, s, e⟩ := F.w082227 hc
  have := add_mem k (LieSubalgebra.smul_mem _ (-1) ((le_sup_right : v482476 g _ ≤ w240665 (w941953 r) T)
    (((F.m1 g r).2.2.1 _ _).2 ⟨S, Submodule.subset_span ((F.w108492 e).2.2 ▸ s), rfl⟩)))
  rw [F.w244611] at this
  simpa using this
theorem w586492 (b : w228282.w772616 g r ℚ) {c : w599178 r ℚ} (hc : c.IsSymm) : v879467 (v453658 1 b c) ∧ IsUnit (v453658 1 b c).det ∧
    (∀ a v S, w238469 a → v453658 1 b c * v602622 0 a v S * (v453658 1 b c)⁻¹ =
      v602622 0 a (v - a * b) (S + w601501 b v - (2 : ℚ)⁻¹ • w601501 b (a * b))) ∧
    ∀ T ∈ w982834 g r, w913766 (v453658 1 b c)⁻¹ T ∈ w982834 g r ∧ w913766 (v453658 1 b c) (w913766 (v453658 1 b c)⁻¹ T) = T ∧
      v918804 (w913766 (v453658 1 b c)⁻¹ T) = v918804 T ∧ w340883 (w913766 (v453658 1 b c)⁻¹ T) = w340883 T - w343542 b := by
  obtain ⟨a1, -, a3⟩ := (F.w066881 g r).1 ℚ
  have p : v879467 (v453658 1 b c) := (a1 _).2 ⟨1, one_mem _, b, c, hc, rfl⟩
  have d := SymplecticGroup.symplectic_det p.1
  refine ⟨p, d, fun a v S h => ?_, fun T h => ?_⟩
  · rw [(a3 1 (one_mem _) b c).2.2 0 a v S h, mul_assoc, mul_nonsing_inv _ d]; simp
  · obtain ⟨m, -, k⟩ := (F.w258653 g r T h).2.2.2 _ (F.w399601 g r _ p).1
    have e := k _ p
    rw [mul_nonsing_inv _ d, ((F.w079641 _).2.2.1 T).1] at e
    refine ⟨m, e.symm, ?_⟩
    generalize w913766 (v453658 1 b c)⁻¹ T = T' at m e
    obtain ⟨w747348, w583709, -⟩ := (F.w894543 g r).1 T' m
    have e2 := ((F.w894543 g r).2.1 _ m.2 (w340883 T') _ w583709).2.2.2.2 1 (one_mem _) b c hc
    rw [show toR (1 : v460876 g ℚ) = 1 from w911321, Matrix.one_mul, ((F.w079641 _).2.2.1 _).1] at e2
    have w694113 := (F.w894543 g r).2.1 _ m.2 (w340883 T' + w343542 b) (w833695 T' + v708981 (w343542 c + (2 : ℝ)⁻¹ • w601501 (w343542 b) (w340883 T')))
      (w583709.add (((hc.map _).add (((F.m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.smul _)).map _))
    rw [e, ← congrArg (w913766 (v453658 1 b c)) w747348]
    exact ⟨((congrArg v918804 e2).trans w694113.2.1).symm, eq_sub_of_add_eq ((congrArg w340883 e2).trans w694113.2.2.1).symm⟩
end w196953
theorem w200442 {m n k : Type} [Fintype n] {U : Submodule ℚ (Matrix n k ℚ)} {ε : Matrix m n ℚ} {e : Matrix m n ℤ}
    {q N K N' : ℕ} (hq : 0 < q) (he : e.map (Int.cast : ℤ → ℚ) = (q : ℚ) • ε) (b : w488775 K e) (h : w591806 U N)
    (le : Fintype.card n * (K * N) ≤ N') : w591806 (U.map (w250711 ε)) N' := by
  rintro _ ⟨A, hA, rfl⟩
  refine (Submodule.mem_comap (f := w250711 ε)).1 (Submodule.span_le.2 ?_ (h hA))
  rintro _ ⟨a, B, hB, rfl⟩
  refine Submodule.mem_comap.2 ((Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 hq.ne')).1 (Submodule.subset_span
    ⟨Submodule.smul_mem _ _ (Submodule.mem_map_of_mem a), e * B, w507898.1 (w006661 (w267958 b (w507898.2 hB)) (by exact_mod_cast le)), ?_⟩))
  rw [show (e * B).map (Int.cast : ℤ → ℚ) = _ from Matrix.map_mul (f := Int.castRingHom ℚ)]
  exact (congrArg (· * _) he).trans (Matrix.smul_mul _ _ _)

end w228282.w642562.G
