import P.M44880
import P.M18914
import P.M18517
import P.M95768
import P.M23627
import P.M41786
import P.M75138

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w925767
open Matrix Module w581521.L w581521.w234091 Set
open w810138.F (w357546)
variable {D : w063846} {U V W : w508236 D.n} {x y : w295602 D.n ℝ}

def w062074 (S : w911996) (D : w063846) : Prop := ∃ c : ℕ, ∀ y k, (S.C D).w231743 k y → D.w296332 y → ∃ N, D.w632472 y N ∧ N ≤ (finrank ℚ k + 2) ^ c

theorem w614672 (h : D.w496948 U y) (h' : D.w496948 V y) (l : V ≤ U) (m : D.w457948 U y ≤ D.w457948 V y) : w398963 U ⊓ D.pp y ≤ w398963 V :=
  (Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (w156905.2 l)) (by rw [w396689 h, w396689 h']; omega)).ge.trans inf_le_left
theorem w710075 (h : D.w496948 U y) (t : D.v970510 V y) (l : V ≤ U) (m : D.w457948 U y ≤ D.w457948 V y) : V ≤ w568142 D U V := by
  have p := w614672 h t.1 l m
  have i : ∀ v, v ∈ w568142 D U V ↔ ∀ u ∈ U, ad D.L ℚ u *ᵥ v ∈ V := fun v => by simp [w568142, Submodule.mem_iInf]
  refine (t.2 (V ⊓ w568142 D U V) (fun a a1 b w747348 => ⟨t.1.2.1 a a1.1 b w747348.1, (i _).2 fun u c => ?_⟩) fun w a =>
    w442435.ge ⟨a.1, w990276.2 fun φ => (i _).2 fun u c => ?_⟩).trans inf_le_right
  · rw [v511422]
    exact add_mem (t.1.2.1 _ ((i a).1 a1.2 u c) b w747348.1) (t.1.2.1 a a1.1 _ ((i b).1 w747348.2 u c))
  · rw [← w717446, ← w691207]
    have n := w922871 h.2.2 _ (h.2.2 u c)
    obtain ⟨a1, w, rfl : ad D.L ℝ y *ᵥ w = _⟩ := a
    have z : ad D.L ℝ (w729349 u + ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ w729349 u) *ᵥ y = 0 := by
      rw [w605519, mulVec_add, w769347 h.1 (x := ad D.L ℝ y *ᵥ w729349 u) ⟨_, rfl⟩, add_neg_cancel, neg_zero]
    have j := v511422 (L := D.L) (w729349 u + ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ w729349 u) y w
    rw [z, w611040, zero_mulVec, zero_add] at j
    have k := p ⟨w383338 h.2.1 _ (add_mem (w663332 c) n) _ (w156905.2 l a1), _, j.symm⟩
    rw [Lie.w059037, w512220, add_mulVec] at k
    exact w990276.1 ((add_mem_cancel_right (w383338 t.1.2.1 _ (p ⟨n, _, rfl⟩) _ a1)).1 k) φ
theorem w318159 (w924829 : F.w311857) (h : D.w496948 U y) (t : D.v970510 V y) (l : V ≤ U) (m : D.w457948 U y ≤ D.w457948 V y) (h' : D.w496948 U x)
    (t' : D.v970510 W x) (l' : W ≤ U) : W ≤ V := by
  have ir := w359305 (L := D.L) (U := U) (V := V) (W := w398963 V) fun u a v b =>
    w663332 ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 (w710075 h t l m b) u) a)
  have n : D.w496948 V x := ⟨h'.1, t.1.2.1, fun v b => by
    obtain ⟨a, a1, a2⟩ := (w924829 D U x h').2.2.1
    have := w796401.1 a2 _ (w663332 (l b))
    rw [w605519, neg_eq_zero, w550753, sub_mulVec, sub_eq_zero] at this
    exact this ▸ ir a a1 _ (w663332 b)⟩
  exact t'.2 V t.1.2.1 ((inf_le_inf_right _ (w156905.2 l')).trans (w614672 h' n l ((w098722 h h'.1).trans (m.trans (w098722 n h.1)))))
theorem w471515 {Γ : Subgroup (w473129 D.n)} {γ} (g : γ ∈ Γ) (S : Set (w295602 D.n ℝ)) : w059429 Γ (v089970 γ '' S) = w059429 Γ S := Subset.antisymm
  (by rintro _ ⟨δ, a, _, ⟨z, b, rfl⟩, rfl⟩; exact ⟨δ * γ, mul_mem a g, z, b, (v286093.w963817 _ _ _).symm⟩)
  (by rintro _ ⟨δ, a, z, b, rfl⟩; exact ⟨δ * γ⁻¹, mul_mem a (inv_mem g), _, ⟨z, b, rfl⟩, by rw [← v286093.w963817, inv_mul_cancel_right]⟩)
theorem w161922 {Γ : Subgroup (w473129 D.n)} {γ} (g : γ ∈ Γ) {S : Set (w295602 D.n ℝ)} (h : x ∈ w059429 Γ S) : v089970 γ x ∈ w059429 Γ S :=
  let ⟨δ, a, z, b, e⟩ := h; ⟨γ * δ, mul_mem g a, z, b, by rw [v286093.w963817, e]⟩
theorem w063210 (lv : F.w249175) (w485162 : F.w814132) (w599009 : F.w997614) (h : D.w496948 U y) (a : x ∈ w059429 (D.w499190 3) (D.v460018 U y)) : ∃ V, D.w496948 V x ∧
    w059429 (D.w499190 3) (D.v460018 V x) = w059429 (D.w499190 3) (D.v460018 U y) ∧ (D.v970510 U y → D.v970510 V x) ∧ ∀ N, D.v699124 U N → D.v699124 V N := by
  obtain ⟨γ, g, z, b, rfl⟩ := a
  have w109143 := (((lv D 3).1 γ).1 g).1
  obtain ⟨c1, c2, -⟩ := v286093.v159054 lv w599009 w109143 (w021238 h b)
  refine ⟨_, c1, by rw [← c2, w471515 g, v286093.w898133 b.2], fun t => ?_, fun N => v286093.w497516 w109143⟩
  have := (w599009 D D _ U z ((lv D 3).2 γ w109143) (w021238 h b)).2.2.2.2 (((w485162 D U y).2 t).1 z b)
  rwa [v286093.w555126] at this
theorem w631722 {t} (h : D.w496948 U y) (a : D.w668408 V y) (l : U ≤ V) (m : D.w457948 V y ≤ D.w457948 U y) (p : w290982 D U t y) : D.w296332 y := by
  refine (w645506 h.1).2 (eq_bot_iff.2 fun w b => neg_eq_zero.1 ?_)
  have c := (w566471.w154488 h.1).2 (p.2 _ p.1 (w567354 _))
  have : ad D.L ℝ y *ᵥ w = 0 := w922871 (W := ⊥) (U := U ⊓ D.v804134 y) (fun z e => p.2 z e.1 (w860166.1 c z e.2)) w
    (w442435.ge ⟨w614672 (w115923 a) h l m ⟨w156905.2 (sInf_le a.2) b.1, b.2⟩, b.1⟩)
  rw [← w769347 h.1 b.2, this, mulVec_zero]

theorem w138540 (re : w883958) (w222901 : w112019) (m0 : v132643) (pt : w453409) (t1 : v999912) (t2 : w074002) (w823203 : w561525) (w748634 : w276988) (C : D.v410370) (X : ℕ) :
    ∃ c : ℕ, ∀ y₀ k, C.w231743 k y₀ → ∃ γ ∈ D.w499190 3, ∀ U, D.v970510 U (v089970 γ y₀) → D.v699124 U X → ∃ y₁ ∈ D.v460018 U (v089970 γ y₀), ∃ t k₁,
      w290982 D U t y₁ ∧ C.w231743 k₁ y₁ ∧ finrank ℚ k₁ ≤ finrank ℚ k * c := by
  classical
  obtain ⟨c, PP, c0, re⟩ := re D
  choose A w222901 using fun P => w222901 D P c c0
  choose κ w823203 using fun P P' => w823203 D P P' c c0
  obtain ⟨t, pt⟩ := pt D
  obtain ⟨B, hB⟩ := w566471.w837111 D t
  refine ⟨PP.sup fun P => ∑ P' ∈ PP, (X + B * ⌈A P * X ^ 2⌉₊ ^ 2 + 2) ^ κ P P', fun y₀ k hk => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y₀ hk.1
  replace hk := (w748634 D _ k y₀ hk).1 γ hγ
  refine ⟨γ, hγ, fun U w109547 de => ?_⟩
  generalize v089970 γ y₀ = y at *
  obtain ⟨v, w573381, w165243⟩ := w222901 P U y X hr w109547.1 de
  obtain ⟨y₁, w, w524655⟩ := t1 D t U y X v pt w109547.1 ⟨de.1, w165243⟩
  choose Q w430135 hQ using fun P' => w823203 P P' y U X (B * ⌈A P * X ^ 2⌉₊ ^ 2) hr w109547 de
  have tr := hB v ⌈A P * X ^ 2⌉₊ fun p q => by exact_mod_cast (w573381 p q).trans (Nat.le_ceil _)
  obtain ⟨k₁, i₁, d₁⟩ := (w748634 D _ k y hk).2.2 y₁ (PP.biUnion Q) fun σ hσ => by
    obtain ⟨u, mk⟩ := (w748634 D _ k y hk).2.1 σ hσ
    obtain ⟨t', x, u', a1, a2, a3, w560602⟩ := t2 D _ σ y u U _ y₁ mk w109547 w w524655
    obtain ⟨δ, hδ, P', hP', r'⟩ := re x a1.1
    exact ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' t' x a1 δ hδ a3 (w560602 ▸ tr) r'⟩, _,
      ((m0 D (w964141 C) σ y₁ x u' a2).2.2.1 δ hδ).1⟩
  exact ⟨y₁, w, _, k₁, w524655, i₁, d₁.trans (Nat.mul_le_mul_left _ ((Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun P' _ => w430135 P')).trans (Finset.le_sup 
      (f := fun P => ∑ P' ∈ PP, (X + B * ⌈A P * X ^ 2⌉₊ ^ 2 + 2) ^ κ P P') hP)))⟩
theorem w181628 {a b d e : ℕ} (d0 : 0 < d) (c : ℕ) : (a * d ^ e + b) ^ c ≤ (a + b) ^ c * d ^ (e * c) := by
  rw [pow_mul, ← mul_pow, add_mul]
  exact Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (pow_pos d0 e)) _) c

def w781610 (S : w911996) (D : w063846) : Prop := ∀ V, w810138.F.w989219 D.X (w357546 ((S.C D).θ 3)) V → {Q | w892880 D.w060384 V Q}.Finite
theorem w420132 (n1 : w810138.F.w966260) (w595371 : w810138.F.w738794) (p2 : w810138.F.w260135) (w042049 : w810138.F.w645496) (a0 : w372129) (lv : F.w249175) (w924829 : F.w311857) (w497427 : F.w973823)
    (w485162 : F.w814132) (w811016 : F.w753698) (w599009 : F.w997614) (w059456 : F.w406020) (w331580 : F.w410663) (t0 : F.w321718) (re : w883958) (w222901 : w112019) (al : w655437)
    (w557745 : w943397) (sc : w701412) (w579066 : G.w993623) (ge : G.w797647) (m0 : v132643) (pt : w453409) (t1 : v999912) (t2 : w074002) (w823203 : w561525) (w748634 : w276988) (w874698 : v206540)
    (w673434 : w811975) (S : w911996) (w040329 : w062074 S D) : w781610 S D := fun V v => by
  obtain ⟨B, hζ⟩ := (S.C D).base 3 three_pos dvd_rfl
  obtain ⟨s1, s2⟩ := t0 D 3 _ _ _ three_pos dvd_rfl B rfl
  replace al := al D 3 _ _ _ three_pos dvd_rfl B
  obtain ⟨𝒰, f, ge⟩ := ge D 3 _ _ _ three_pos dvd_rfl B V v
  have f' := f.biUnion (t := fun U => {W | ∃ y, D.w496948 U y ∧ W ≤ U ∧ D.v970510 W y ∧ D.w457948 U y ≤ D.w457948 W y}) fun U _ =>
    Set.Subsingleton.finite fun W ⟨x, a1, a2, a3, w560602⟩ W' ⟨y, w747348, w583709, w462446, w810668⟩ =>
      (w318159 w924829 w747348 w462446 w583709 w810668 a1 a3 a2).antisymm (w318159 w924829 a1 a3 a2 w560602 w747348 w462446 w583709)
  choose! X hX using fun (W : w508236 D.n) (h : ∃ y, D.w496948 W y) => (w924829 D W _ h.choose_spec).1
  choose c pd using w138540 re w222901 m0 pt t1 t2 w823203 w748634 (S.C D)
  obtain ⟨M, hM⟩ := (f'.image fun W => X W + c (X W)).bddAbove
  obtain ⟨e, fl⟩ := w566471.w397363 (κ := Fin ((S.C D).r 3)) hζ
  obtain ⟨c₁, w040329⟩ := w040329
  obtain ⟨c₂, w673434⟩ := w673434 D
  refine a0 _ _ _ _ _ _ _ _ _ B.model (sc S D) (w557745 D _ _ _ B) V v.1
    ⟨((e * M + 2) ^ c₁ + (M + 2)) ^ c₂, 1 * c₁ * c₂, fun Q q d x hx g => ?_⟩
  obtain ⟨U₂, y₂, w415134, e₂⟩ := (s1 Q).1 q.1.1
  have ws : G.w930344 D 3 Q := ⟨U₂, y₂, w115923 w415134, e₂⟩
  obtain ⟨U, u, y, n, i⟩ := ge Q (w196497 n1 (w595371 _ _ _ _ _ B.model).1 (w579066 D 3 _ _ _ three_pos dvd_rfl B).1 ⟨⟨ws, q.1.2⟩, by
    rintro _ ⟨⟨U, y, n, rfl⟩, t⟩ l
    obtain ⟨z, w617143, w020316⟩ := closure_nonempty_iff.1 ⟨_, (w059456 D).2.2 U₂ y₂ w415134⟩
    obtain ⟨W, n', e', -⟩ := w063210 lv w485162 w599009 n (l (e₂.ge (v286093.w828154 _ _ w617143)))
    obtain ⟨w456038, w475049⟩ := (w811016 D W z).2 n'
    rw [((w059456 D).2.1 z w617143.1).1 w020316] at w475049
    exact q.2 ⟨(s1 _).2 ⟨_, z, w456038, by rw [← e', ((w497427 D W z n').2.1 _ (w115923 w456038) fun w a =>
      ⟨a.1, w156905.2 le_sup_left a.2⟩).2   (by omega)]⟩, t⟩ l⟩)
  obtain ⟨W, w247127, w187560, w850106⟩ := (w485162 D U y).1 n
  have w137746 : Q = w059429 (D.w499190 3) (D.v460018 W y) := w850106 ▸ i.1.2.antisymm (i.2 ⟨ws, subset_rfl⟩)
  have hm : X W + c (X W) ≤ M := hM ⟨W, mem_biUnion u ⟨y, n, w247127, w187560, ((w497427 D U y n).2.1 W w187560.1 w850106.ge).1⟩, rfl⟩
  obtain ⟨d0, k, w456038, w475049, w303567, w614456⟩ := fl d _ g
  obtain ⟨γ, hγ, pd⟩ := pd (X W) x k ⟨(v805736.w446365.w844588.1 v.1).1 (q.1.2 hx), w456038, w475049, w303567⟩
  obtain ⟨W', n', e', w109547, de⟩ := w063210 lv w485162 w599009 w187560.1 (w161922 hγ (w137746.le hx))
  replace w109547 := w109547 w187560
  replace de := de _ (hX W ⟨y, w187560.1⟩)
  obtain ⟨y₁, a1, t, k₁, a2, a3, w560602⟩ := pd W' w109547 de
  generalize v089970 γ x = x' at *
  rw [← w137746] at e'
  obtain ⟨δ, hδ, w582664⟩ := (w331580 D U₂ y₂ (w115923 w415134)).2 3 W' x' n' ((v286093.w828154 _ _).trans (e'.trans e₂).le)
  obtain ⟨w747348, w583709, w462446⟩ := v286093.v159054 lv w599009 (((lv D 3).1 δ).1 hδ).1 (w115923 w415134)
  rw [w583709] at w582664
  have le := ((w485162 D W' x').2 w109547).2.2 _ _ w747348 w582664
  have w541859 := fun z (a : z ∈ D.v460018 W' x') => ((w811016 D _ _).1 ⟨w747348.1, w747348.2.1, v286093.w035153 w415134.2.2⟩).1 z (w582664 a)
  have m₃ := fun z (a : z ∈ D.v460018 W' x') => (((w497427 D _ _ w747348).1 z (w582664 a)).2.trans w462446).trans (al _ _ (w115923 w415134)).2.symm
  rw [← e₂] at m₃
  obtain ⟨N₁, c1, c2⟩ := w040329 y₁ k₁ a3 (w631722 (w021238 n' a1) (w541859 _ a1) le (by
    rw [m₃ _ a1, ((w497427 D _ _ n').1 _ a1).2, ← (al _ _ n').2, e']) a2)
  obtain ⟨p, p1, -, p2⟩ := gen p2 w042049 B.model (sc S D) w477336 q.1.1
  obtain ⟨β, hβ, p₀, w042049, rfl⟩ := e'.ge p1
  have e₀ : D.w245002 p₀ = Q := ((s2 p₀ w042049.1).1.2 ⟨q.1.1, e'.le (v286093.w828154 _ _ w042049)⟩).antisymm (p2.ge.trans
    ((s2 _ ((v805736.w446365.w844588.1 v.1).1 (q.1.2 p1))).1.2 ⟨(s2 p₀ w042049.1).1.1.1, w161922 hβ (s2 p₀ w042049.1).1.1.2⟩))
  obtain ⟨N, w915672, w905775⟩ := w673434 W' p₀ y₁ _ N₁ (w021238 n' w042049) ((((w485162 D W' x').2 w109547).1 p₀ w042049).2 _ (w958473 w042049.1).2.1
    ((inf_le_inf_right _ (w156905.2 le)).trans (w614672 (w115923 (w541859 _ w042049)) (w115923 (w958473 w042049.1)) (sInf_le (w541859 _ w042049).2)
      (by rw [m₃ _ w042049, ← e₀]; exact (s2 p₀ w042049.1).2.1.le)))) ((v286093.w898133 w042049.2).ge a1) de c1
  refine ⟨N, w905775.trans (le_trans (Nat.pow_le_pow_left ?_ _) (w181628 d0 c₂)),
    e₀ ▸ ((s2 p₀ w042049.1).2.2 N).2 (((w874698 D).2 p₀ w042049.1).2 N w915672).2⟩
  have : N₁ ≤ (e * M + 2) ^ c₁ * d ^ (1 * c₁) := c2.trans (le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right (w560602.trans
    ((Nat.mul_le_mul w614456 (show _ ≤ M by omega)).trans_eq (by ring))) 2) _) (w181628 d0 c₁))
  omega

open v568754 in
theorem w499190 (n1 : w810138.F.w966260) (w705934 : w810138.F.w537396) (w595371 : w810138.F.w738794) (p2 : w810138.F.w260135) (lv : F.w249175) (w959335 : w288750) (w899098 : w950072) (ho : w444342) (w603763 : w812411)
    (fr : v568754.w846000) (sp : v568754.w865545) (w669737 : w849985) (S : w911996) (h : ∀ D, w781610 S D) : w361060 := by
  suffices k : ∀ (D : w063846) Γ, v724242 D.L D.y₀ Γ → ∀ V, w989219 D.L D.y₀ Γ V → {Q | w892880 (w733592 D.L D.y₀ Γ) V Q}.Finite ∧
      ∀ T, w733592 D.L D.y₀ Γ T → T ⊆ V → ∃ Q, w892880 (w733592 D.L D.y₀ Γ) V Q ∧ T ⊆ Q from
    fun n L J Γ m ar => ⟨w669737 n L J Γ m ar, k ⟨n, L, J, m⟩ Γ ar⟩
  intro D Γ ar V v
  obtain ⟨Λ, g1, w166225, le, w414664, nm, c, c', n0, n', -, sp, e⟩ := w537204 (D := D) n1 w595371 p2 lv w959335 w899098 ho w603763 fr sp
    ((S.C D).base 3 three_pos dvd_rfl).1 ar
  have s : ∀ Q, w733592 D.L D.y₀ Λ Q → w810138.F.w989219 D.X (w296653 D Λ) Q := by
    rintro _ ⟨U, a, ⟨x, b⟩, rfl⟩
    obtain ⟨w456038, w475049⟩ := w405687 (D := D) ⟨b.1, a, b.2⟩
    exact (congrArg (fun W => w810138.F.w989219 D.X (w296653 D Λ) (w059429 Λ W)) w475049).mpr (sp U x w456038)
  have s2 : ∀ Q, w733592 D.L D.y₀ Γ Q ↔ ∃ T, w733592 D.L D.y₀ Λ T ∧ Q = w810138.F.v609327 (fun γ : Γ => v089970 γ.1) ⊤ T := fun Q => by
    simpa only [w415444 (D := D)] using w927567 (D := D) le Q
  have w570428 := (w705934 _ _ (fun γ : Γ => v089970 γ.1) ⊤ D.X (w296653 D Λ) (w296653 D Γ) _ (fun Q => ∃ T, _ ∧ Q = _) n' c'.act c'.w590779 c'.cl
    (fun T t γ g => v805736.w446365.w357232 c'.act c'.w590779 g t) (fun _ => Iff.rfl)
    ⟨fun _ t => t, fun W w => ⟨W, ⟨w, subset_rfl⟩, fun _ t => t.2⟩⟩).1
  refine ⟨w947446 n1 n' c' s s2 (w231199 n1 n' c s
    (fun Q => by simpa only [w415444 (D := D)] using w927567 (D := D) w414664 Q) n0 ?_ (h D)) (e ▸ v.1), fun T => w520101 n1 w570428 fun Q q => ?_⟩
  · rintro _ ⟨U, a, b, rfl⟩ γ
    obtain ⟨U', a', e⟩ := w459572 (D := D) lv (w166225 γ.2) a
    exact ⟨U', a', e ▸ b.image _, (w992061 nm (w166225 γ.2) _).trans (congrArg _ e)⟩
  · obtain ⟨T, t, rfl⟩ := (s2 Q).1 q
    exact c'.v121055 (s T t)
end w581521.w925767
