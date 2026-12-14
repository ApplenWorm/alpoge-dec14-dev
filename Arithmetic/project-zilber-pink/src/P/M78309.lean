import P.M00708
import P.M85756

set_option autoImplicit false
noncomputable section
namespace w399838.w561525.w105255
open w581521 Matrix Complex w581521.L w581521.w926680.A w581521.w569026.w544176 Function
open W (v699051 w748115 v426578 w039537)
open w926680 (w277309 w380327 w816164 w738794)
open w964983 (v930430 w731612)
open w964983.P (w350410 w893910)
open w693945 (v381367 w220534 w857491 v665522 w249014)
variable {F : ℕ → ℕ}

theorem w423326 (g : w265480 F) (dec : w924324 F) {D : w063846} {R : ℕ} (sd : w224615 D R) : ∃ (m : ℕ) (E : Fin m → w063846) (π : _) (ι : _), v821721 D E π ι ∧
    ∀ j, w224615 (E j) (A 2 (F R)) ∧ w599178 (F R) (π j) ∧ w599178 (F R) (ι j) ∧ (E j).n ≤ F R := by
  obtain ⟨m, E, π, ι, a, b⟩ := dec D R sd
  choose a1 a2 a3 w560602 w531508 w142267 a7 using a
  have s := w892406 sd (w963061 g R)
  refine ⟨m, fun j => w964983.P.w744003 (v080706 (w531508 j) w350410), π, ι, ⟨fun j => ⟨fun e => (a2 j).1 ?_, (a2 j).2⟩, fun j => ⟨(w531508 j).1, fun y u =>
    (w964983.P.w088943 _).ge (v080706 (w531508 j) u)⟩, w142267, fun i j => a7 j i, fun y u => (Finset.sum_congr rfl fun j _ =>
      (w569026.w725121.w528135 _ _ _).symm).trans (b y u), fun _ => rfl⟩, fun j => ⟨⟨w693945.w641148 s.1, (w892406 (a1 j) (w214441 2 _)).2.1,
        w062780 s.1 s.2.1.1 (a3 j) s.2.2⟩, a3 j, w560602 j, (a1 j).2.1.1⟩⟩
  obtain ⟨v, -, k, -⟩ := ((v424036 (E j)).2.2.2.2 _ (v080706 (w531508 j) w350410)).2.2.1 _ w350410
  rw [k, show w343542 (π j) *ᵥ D.y₀ = 0 from e, mulVec_zero]

variable {D : w063846} {m : ℕ} {E : Fin m → w063846} {π : ∀ j, Matrix (Fin (E j).n) (Fin D.n) ℚ} {ι : ∀ j, Matrix (Fin D.n) (Fin (E j).n) ℚ}
  {B : ℕ} (cn : w964983.w731612) (w595371 : w738794) (g : w265480 F) (c : v821721 D E π ι) (sd : w224615 D B)
  (h : ∀ j, w161096 F (E j) (F (F B)) ∧ w599178 (F B) (π j) ∧ w599178 (F B) (ι j) ∧ (E j).n ≤ F B)
theorem w523034 {R} {x : ∀ j, w295602 (E j).n ℝ} (b : w524132 R) (l : m ≤ R) (h : ∀ j, w436018 ℝ (A 2 R) (w343542 (ι j) *ᵥ x j)) :
    w436018 ℝ (A 3 R) (w284578 ι x) := fun i => by
  have := w223394 (f := fun j => (w343542 (ι j) *ᵥ x j) i.1) (w693945.w641148 (j := 2) b) (v381367 ((Fintype.card_fin _).trans_le l)) fun j => h j i
  rwa [w541192, ← Finset.sum_apply] at this
section
include cn w595371 g c sd h
theorem w597172 {Γ} (l : w816164 D Γ B) (k j) : ∃ (Γ' : _) (T : Finset _) (s : _ → _ → ℂ), w816164 (E j) Γ' (F (F B)) ∧ ↑T ⊆ (E j).X ∧
    T.card ≤ F (F (F B)) * (k + 1) ^ v426578 (E j) ∧ (∀ t, s t ∈ w164613 (E j) Γ' k) ∧ ∀ f ∈ w164613 D Γ k, ∀ x, (∀ i, x i ∈ (E i).X) →
      (fun t => f (w284578 ι (update x j t))) ∈ w164613 (E j) Γ' k ∧ f (w284578 ι x) = ∑ t ∈ T, f (w284578 ι (update x j t)) * s t (x j) := by
  have b := (w892406 sd (w963061 g B)).1
  obtain ⟨Γ', l', t⟩ := c.v276258 (fun j => w011351 (h j).2.1) (fun j => w011351 (h j).2.2.1) cn w595371 (Nat.factorial_pos _) l j
  have d := w249014 b (j := 0) le_rfl
  replace l' := w157467 l' (toF g (v665522 b (v381367 (w963061 g B)) (w857491 b (v665522 b (w220534 b (by omega)) (v665522 b d d))
    (w857491 b (v381367 (h j).2.2.2) (w220534 b (by omega))))))
  obtain ⟨T, s, t1, t2, w823203, w748634⟩ := w317477 (w164613 (E j) Γ' k) (E j).X fun n f p q => (h j).1.dim _ le_rfl Γ' k n f l' (fun i => w169351.2 (p i)) q
  exact ⟨Γ', T, s, l', t1, t2, w823203, fun f p x q => ⟨t k f p x q, by simpa only [update_eq_self] using w748634 _ (t k f p x q) _ (q j)⟩⟩
theorem w967177 {Γ k n} {f : _ → Fin n → ℂ} (l : w816164 D Γ B) (p : ∀ i, w380327 D Γ 1 k (f · i)) (q : w670450 D f) :
    n ≤ w733626 F B * (k + 1) ^ v426578 D := by
  choose Γ' T s _ t1 t2 _ w748634 using w597172 cn w595371 g c sd h l k
  have b := w892406 sd ((w963061 g B).trans ((w963061 g _).trans (w963061 g _)))
  have : LinearIndependent ℂ fun i (t : ∀ j, T j) => f (w284578 ι fun j => t j) i := Fintype.linearIndependent_iff.2 fun a z =>
    Fintype.linearIndependent_iff.1 q a (funext fun y => by
      have w : (∑ i, a i • (f · i)) ∈ w164613 D Γ k := sum_mem fun i _ => Submodule.smul_mem _ _ (w169351.1 (p i))
      have := w746703 t1 (f := fun x => (∑ i, a i • (f · i)) (w284578 ι x)) (fun j x u v => (w748634 j _ w x u).2.trans
        (Finset.sum_eq_zero fun t r => mul_eq_zero_of_left (v t r) _)) (fun x u => by
          simpa using congrFun z fun j => ⟨x j, u j⟩) _ fun j => v080706 (c.h j) y.2
      simpa [show w284578 ι (fun j => w343542 (π j) *ᵥ y.1) = y from c.p _ y.2] using this)
  have := this.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_pi] at this
  refine (this.trans (Finset.prod_le_prod' fun j _ => (Fintype.card_coe _).trans_le (t2 j))).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, Finset.prod_pow_eq_pow_sum]
  exact Nat.mul_le_mul (w974910 g (w857491 b.1 (j := 0) le_rfl (c.w206267.trans b.2.1.1))) (Nat.pow_le_pow_right k.succ_pos c.w113901)
theorem w032984 {Γ k f} (a : k ≤ B) (l : w816164 D Γ B) (p : w380327 D Γ 1 k f) (q : ∀ y, w145145 D (w733626 F B) y → f y = 0) : ∀ y ∈ D.X, f y = 0 := by
  choose Γ' _ _ t0 _ _ _ w748634 using w597172 cn w595371 g c sd h l k
  have e := (w963061 g (F B)).trans (w963061 g _)
  have b := w892406 sd ((w963061 g B).trans e)
  intro y hy
  rw [← c.p y hy]
  refine w746703 (X := fun j => (E j).X) (T := fun j => {t | w145145 (E j) (F (F (F B))) t}) (fun j t u => u.1.1) (f := fun x => f (w284578 ι x))
    (fun j x u v => ?_) (fun x u => q _ ⟨c.w112039 fun j => (u j).1, w914524 (w523034 b.1 (c.w206267.trans b.2.1.1) fun j =>
      w062780 b.1 ((h j).2.2.2.trans e) (w412931 (h j).2.2.1 e) (u j).2) (w974910 g (j := 3) le_rfl)⟩) _ fun j => v080706 (c.h j) hy
  simpa only [update_eq_self] using (h j).1.w345994 _ le_rfl _ k (a.trans ((w963061 g B).trans (w963061 g _))) _ (t0 j)
    (w169351.2 (w748634 j f (w169351.1 p) x u).1) v _ (u j)
theorem w030729 (w603763 : w964983.w418758) (fg : w569026.w541723) (sr : ∀ j, w170516 F (E j) (F (F B))) {M} (lv : v080436 M B) :
    ∃ Γ ≤ D.w499190 M, ∃ k r u, w619618 (r := r) (w733626 F) D B Γ k u := by
  have b := (w892406 sd (w963061 g B)).1
  have hd := fun j => w011351 (h j).2.1
  have hd' := fun j => w011351 (h j).2.2.1
  have d1 : (F B).factorial ≤ A 1 (F B) := w249014 b (j := 0) le_rfl
  have d0 := (F B).factorial_pos
  generalize (F B).factorial = d at hd hd' d0 d1
  have w314287 := mul_pos lv.1 (mul_pos d0 d0)
  have d2 : d * d ≤ A 2 (F B) := v665522 b d1 d1
  have w966260 : M * (d * d) ≤ A 3 (F B) := v665522 b (v381367 (lv.2.2.trans (w963061 g B))) d2
  choose Γ l k r u s using fun j => sr j _ le_rfl (M * (d * d) * (d * d)) ⟨mul_pos w314287 (mul_pos d0 d0),
    (lv.2.1.mul_right _).mul_right _, toF g (j := 4) (v665522 b w966260 (w693945.up d2))⟩
  choose a ha using fun j => Finset.dvd_prod_of_mem k (Finset.mem_univ j)
  have w694113 := (w963061 g B).trans ((w963061 g _).trans (w963061 g _))
  have w462446 := w892406 sd w694113
  have w894543 : (Finset.univ : Finset (Fin m)).card ≤ F (F (F B)) := (Finset.card_fin m).trans_le (c.w206267.trans w462446.2.1.1)
  have K0 : 0 < ∏ j, k j := Finset.prod_pos fun j _ => (s j).w357546.2.1
  have w258653 : F (F (F B)) ^ (Finset.univ : Finset (Fin m)).card ≤ A 1 (F (F (F B))) := w857491 w462446.1 (j := 0) le_rfl w894543
  have K1 := (Finset.prod_le_pow_card _ k _ fun j _ => le_of_add_le_left (s j).sz.2.1).trans w258653
  generalize ∏ j, k j = K at ha K0 K1
  have a0 : ∀ j, 0 < a j := fun j => Nat.pos_of_mul_pos_left (K0.trans_eq (ha j))
  have a1 := fun j => (Nat.le_mul_of_pos_left (a j) (s j).w357546.2.1).trans ((ha j).ge.trans K1)
  have nz := fun y (hy : y ∈ D.X) j => w616981 w603763 (s j).w357546.2 (v080706 (c.h j) hy)
  have w899098 := fun j => v498322 (S := w534253 (π j)) (K := D.w499190 (M * (d * d))) (fun γ t => (c.w807418 hd hd' lv.2.1 t j).imp fun _ v =>
    ⟨w912113 lv.2.1 v.1, v.2⟩) (s j).sz.1.2.1.ne'
  have e := (Fintype.equivFin (∀ j, Fin (a j) → Fin (r j))).symm
  have v1 : w816164 D (D.w499190 (M * (d * d)) ⊓ ⨅ j, v024928 (w534253 (π j)) (D.w499190 (M * (d * d))) (Γ j)) (w733626 F B) := by
    have t : (M * (d * d)) ^ D.n ^ 2 ≤ F (F B) :=
      toF g (j := 4) (w857491 b w966260 (w857491 b (j := 2) (v381367 (sd.2.1.1.trans (w963061 g B))) (w220534 b (by omega))))
    refine w157467 (w805267 (Y := A 1 (F (F (F B)))) inf_le_left ?_ w314287 (lv.2.1.mul_right _))
      (w974910 g (j := 2) (v665522 w462446.1 le_rfl (v381367 (t.trans (w963061 g _)))))
    rw [Subgroup.inf_relIndex_left]
    exact ⟨Subgroup.relIndex_iInf_ne_zero fun j => (w899098 j).1, (Subgroup.relIndex_iInf_le _).trans ((Finset.prod_le_pow_card _ _ _
      fun j _ => (w899098 j).2.trans (s j).sz.1.2.2).trans w258653)⟩
  have v2 : Fintype.card (∀ j, Fin (a j) → Fin (r j)) ≤ A 3 (F (F (F B))) := by
    simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (Finset.prod_le_pow_card _ _ (A 2 (F (F (F B)))) fun j _ =>
      w857491 w462446.1 (v381367 (le_of_add_le_right (s j).sz.2.1)) (a1 j)).trans (w857491 w462446.1 le_rfl (v381367 w894543))
  refine ⟨_, inf_le_left.trans (w912113 (dvd_mul_right _ _)), K, _, fun y => w482155 a (fun j => u j (w343542 (π j) *ᵥ y)) ∘ e,
    ⟨v1, w974910 g (j := 4) (w693945.ad w462446.1 (w693945.up K1) v2), fun B' t y p => ?_⟩,
    ⟨fun i => w169351.2 (And.intro ?_ fun γ t y hy => ?_), K0, fun j f p => ?_⟩, fun y hy y' hy' ⟨z, z0, p⟩ => ?_⟩
  · have t1 := g.mono t
    have w823203 := g.mono (g.mono t1)
    choose n z z0 w using fun j => (s j).sz.2.2 _ (g.mono t1) _ ⟨w672386 (c.h j) p.1, w914524 (w062780 (b.trans t1)
      (sd.2.1.1.trans (t.trans (w963061 g _))) (w412931 (h j).2.1 t1) (w914524 p.2 (w963061 g _))) (toF g (j := 2) le_rfl)⟩
    have b' : w524132 (F (F (F B'))) := w462446.1.trans w823203
    refine ⟨fun v => w039350 n (e.surjective.injective_comp_right v), _, Finset.prod_ne_zero_iff.2 fun j (_ : j ∈ Finset.univ) =>
      pow_ne_zero (a j) (z0 j), fun i => ?_⟩
    beta_reduce
    rw [Function.comp_apply, ← w464590 (w := fun j i => z j * u j (w343542 (π j) *ᵥ y) i) fun _ _ => rfl]
    exact w203318 (w875245 (w693945.w641148 (j := 1) (w693945.w641148 (j := 1) b')) (v381367 (v381367 (w894543.trans w823203))) fun j => w875245 (w693945.w641148 (j := 1) b')
      ((Fintype.card_fin _).trans_le ((a1 j).trans (w676590 1 w823203))) fun _ => w203318 (w j _) (w214441 1 _)) (w974910 g (j := 3) (by rw [w541192, w541192]))
  · exact w964983.P.w887782 ((w964983.P.w902096 D).prod_mem (t := Finset.univ) fun j _ => (w964983.P.w902096 D).prod_mem (t := Finset.univ) fun t _ =>
      w467579 (c.h j) (c.b j) (w169351.1 ((s j).w357546.1 (e i j t))).1) fun y _ => by simp only [Function.comp_apply, w482155, Finset.prod_apply]
  · choose _ δ t1 t2 using fun j => w081282.1 (Subgroup.mem_iInf.1 t.2 j)
    rw [c.w793954 t2 hy, ← Finset.prod_pow, Finset.prod_congr rfl fun j _ => (congrArg _ (ha j)).trans (pow_mul _ _ _)]
    exact w464590 (fun j i => (congrArg (u j · i) (w663712 (t2 j) y).symm).trans
      ((w169351.1 ((s j).w357546.1 i)).2 _ (t1 j) _ (v080706 (c.h j) hy))) _
  · choose Γ' T σ t0 t1 _ w823203 w748634 using w597172 cn w595371 g c sd h (Γ := D.w499190 3) ⟨le_rfl, by
      rw [Subgroup.relIndex_self]; exact ⟨one_pos, le_trans (by norm_num) sd.1⟩⟩ (K * j)
    choose C hC using fun i t => w091202 ((fg (E i) _ _ _ _ _ (c.s i) (s i).sz.1 (s i).w357546.2.1 (s i).w357546.1 (s i).w357546.2.2).2 _ _ (a i * j) _
      (t0 i) (by rw [← mul_assoc, ← ha]; exact w169351.2 (w823203 i t)))
    refine ⟨(∑ x ∈ Fintype.piFinset T, ‖f (w284578 ι x)‖) * ∏ i, ∑ t ∈ T i, |C i t|, fun y hy => ((congrArg (‖f ·‖) (c.p y hy)).ge.trans
      (w623496 t1 (ω := fun i x => (∑ t ∈ T i, |C i t|) * (‖u i x‖ ^ a i) ^ j) (f := fun x => ‖f (w284578 ι x)‖) (q := (0 ≤ ·))
        (fun i x z v z0 w => ?_) (fun _ _ _ _ => by positivity) (by positivity) (fun x v => Finset.single_le_sum
          (f := fun x => ‖f (w284578 ι x)‖) (fun _ _ => norm_nonneg _) (Fintype.mem_piFinset.2 v)) _ fun i => v080706 (c.h i) hy)).trans ?_⟩
    · rw [(w748634 i f p x v).2, Finset.sum_mul, Finset.mul_sum, ← pow_mul]
      exact norm_sum_le_of_le _ fun t r => norm_mul_le_of_le (w t r) ((hC i t _ (v i)).trans (by gcongr; exact le_abs_self _))
    rw [Finset.prod_mul_distrib, Finset.prod_pow, ← mul_assoc, e.surjective.pi_norm_comp]
    gcongr
    exact w591593 (nz y hy)
  choose δ t1 t2 using fun j => (s j).sep _ (v080706 (c.h j) hy) _ (v080706 (c.h j) hy')
    (w523322 a0 (nz y hy) z0 (e.surjective.injective_comp_right p) j)
  obtain ⟨γ, v, w⟩ := c.up hd hd' fun j => l j (t1 j)
  exact ⟨γ, ⟨v, Subgroup.mem_iInf.2 fun j => w081282.2 ⟨v, _, t1 j, w j⟩⟩, ((c.p _ hy').symm.trans
    (congrArg (w284578 ι) (funext t2))).trans (c.w353548 (la v) w hy).symm⟩
end
include cn w595371 g in
theorem w938532 (w603763 : w964983.w418758) (fg : w569026.w541723) : w956105 F := fun dec red hs D R sd => by
  obtain ⟨m, E, π, ι, c, h⟩ := w423326 g dec sd
  have l : ∀ B ≥ R, A 2 (F R) ≤ F (F B) := fun B b => (toF g (j := 2) le_rfl).trans (g.mono (g.mono b))
  have k := fun B (b : B ≥ R) j => And.intro ((hs _ _ (h j).1 (c.s j)).1.mono le_rfl (l B b)) (And.intro (w412931 (h j).2.1 (g.mono b))
    (And.intro (w412931 (h j).2.2.1 (g.mono b)) ((h j).2.2.2.trans (g.mono b))))
  exact ⟨⟨sd, fun B b _ _ _ _ => w967177 cn w595371 g c (w892406 sd b) (k B b), fun B b _ _ a _ => w032984 cn w595371 g c (w892406 sd b) (k B b) a,
    fun B b M v => w893988 ((red D B (w892406 sd b)).2.2 M v.1 v.2.2) (w429721 g (j := 1) (k := 99) (by omega) B)⟩,
    fun B b _ => w030729 cn w595371 g c (w892406 sd b) (k B b) w603763 fg fun j => (hs _ _ (h j).1 (c.s j)).2.mono le_rfl (l B b)⟩

end w399838.w561525.w105255
