import P.M80489

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w419881.w933832
open w419881.w688233 w419881.w688233.w707904
variable {Γ : w632472} {ι κ : Γ.α → Type} [∀ a, w707904 (ι a)] [∀ a, w707904 (κ a)] {P : Γ.α → Prop} {F G H : Γ.α → ℂ} {n : Γ.α → ℕ}
theorem v799560 (Γ : w632472) (z : (U Γ).α) : (U Γ).arr z 1 = z.2 () := (w329752 (Γ.arr z.1) (Function.extend cd z.2 0) 0).trans (w720762 z.2)
theorem v865427 (Γ : w632472) (z : (U Γ).α) : (U Γ).arr z 3 = 0 := (w329752 (Γ.arr z.1) (Function.extend cd z.2 0) 1).trans (w780557 z.2)
theorem v150566 (Γ : w632472) (z : (U Γ).α) (n : ℕ) : (U Γ).arr z (2 * n) = Γ.arr z.1 n := w610320 (Γ.arr z.1) (Function.extend cd z.2 0) n
theorem w881442 (t : ℕ → ℂ) (c : ℕ) : (t ∘ fun m => if m = 1 then c else m + 1) 0 =
    (t ∘ fun m => if m = 1 then c else m + 1) 1 + (t ∘ fun m => if m = 1 then c else m + 1) 2 ↔ t 1 = t c + t 3 := by simp
namespace K
variable (k : K)
include k
theorem w543596 (R : ℂ → ℂ → ℂ → Prop) (hR : Γ.L.G fun _ t => R (t 0) (t 1) (t 2)) (hF : w193074 Γ F) (hG : w193074 Γ G) (hH : w193074 Γ H) :
    w418122 Γ fun a => R (F a) (G a) (H a) := by
  have h : w418122 (U (U (U Γ))) fun z => R (z.2 ()) (z.1.2 ()) (z.1.1.2 ()) := by
    refine ⟨_, Γ.L.w876644 _ id _ hR .id w042049, fun z => ?_⟩
    have e0 : (U (U (U Γ))).arr z 1 = z.2 () := v799560 (U (U Γ)) z
    have e1 : (U (U (U Γ))).arr z 2 = z.1.2 () := (v150566 (U (U Γ)) z 1).trans (v799560 (U Γ) z.1)
    have e2 : (U (U (U Γ))).arr z 4 = z.1.1.2 () := (v150566 (U (U Γ)) z 2).trans ((v150566 (U Γ) z.1 1).trans (v799560 Γ z.1.1))
    exact (Iff.of_eq (congr (congr (congrArg R e0.symm) e1.symm) e2.symm) :)
  exact (k.w451419 (k.w451419 (k.w451419 h (k.w788783 (k.w788783 hF))) (k.w788783 hG)) hH :)
theorem w425014 (hF : w193074 Γ F) (hG : w193074 Γ G) (hH : w193074 Γ H) : w418122 Γ fun a => F a = G a + H a := (k.w543596 (fun x y z => x = y + z) Γ.L.add hF hG hH :)
theorem w517237 (hF : w193074 Γ F) (hG : w193074 Γ G) (hH : w193074 Γ H) : w418122 Γ fun a => F a = G a * H a := (k.w543596 (fun x y z => x = y * z) Γ.L.mul hF hG hH :)
theorem add (hF : w193074 Γ F) (hG : w193074 Γ G) : w193074 Γ fun a => F a + G a := (k.w425014 (k.v910903 Γ) (k.w788783 hF) (k.w788783 hG) :)
theorem mul (hF : w193074 Γ F) (hG : w193074 Γ G) : w193074 Γ fun a => F a * G a := (k.w517237 (k.v910903 Γ) (k.w788783 hF) (k.w788783 hG) :)
theorem w301269 (hF : w193074 Γ F) (hG : w193074 Γ G) : w193074 Γ fun a => F a - G a :=
  v694194 (k.w425014 (k.w788783 hF) (k.v910903 Γ) (k.w788783 hG)) fun _ => eq_sub_iff_add_eq.trans eq_comm
theorem v665726 (Γ : w632472) : w193074 Γ fun _ => 0 := v694194 (k.w425014 (k.v910903 Γ) (k.v910903 Γ) (k.v910903 Γ)) fun _ => left_eq_add.symm
theorem v122109 (Γ : w632472) : w193074 Γ fun _ => 1 :=
  v694194 (k.v873474 (k.w517237 (k.v910903 Γ) (k.v910903 Γ) (k.v910903 Γ)) (k.v560486 (k.w425014 (k.v910903 Γ) (k.v910903 Γ) (k.v910903 Γ)))) fun _ => w801377 _
theorem w768951 [DecidablePred P] (h : w418122 Γ P) (hF : w193074 Γ F) (hG : w193074 Γ G) : w193074 Γ fun a => if P a then F a else G a :=
  v694194 (k.w780968 (k.w590779 (k.v665522 Γ) h) (k.eq (k.v910903 Γ) (k.w788783 hF)) (k.eq (k.v910903 Γ) (k.w788783 hG))) fun _ => w229764 _ _ _
theorem v754230 (hn : w417231 Γ n) : w193074 Γ fun a => Γ.arr a (n a) := by
  obtain ⟨g, hg, e⟩ := hn
  refine ⟨_, Γ.L.w876644 _ id _ Γ.L.add .id (v180813 hg), fun z => ?_⟩
  have e1 : (U Γ).arr z (2 * g (Γ.enc z.1)) = Γ.arr z.1 (n z.1) := (v150566 Γ z _).trans (congrArg (Γ.arr z.1) (e z.1).symm)
  refine Iff.trans ?_ (w881442 ((U Γ).arr z) (2 * g (Γ.enc z.1))).symm
  show z.2 () = Γ.arr z.1 (n z.1) ↔ _
  rw [v799560, e1, v865427, add_zero]

theorem w375814 [∀ a, Fintype (ι a)] (t : w568236 Γ ι) (hn : w417231 Γ n) (s : ∀ a, ℕ → ι a → ℂ) (ψ : ∀ a, ℕ → (ι a → ℂ) → ι a → ℂ)
    (h0 : w193074 (Γ.w899098 ι) fun z => s z.1 0 z.2)
    (hψ : w193074 (((N Γ).w427383 fun z => ι z.1).w899098 fun z => ι z.1.1) fun w => ψ w.1.1.1 w.1.1.2 w.1.2 w.2)
    (hs : ∀ a m, s a (m + 1) = ψ a m (s a m)) : w193074 (Γ.w899098 ι) fun z => s z.1 (n z.1) z.2 := by
  have n1 : w417231 Γ fun a => n a + 1 := w458657 hn _ .succ fun _ => rfl
  have w038260 := k.w504903 (k.w589363 n1) t
  have w636913 := k.v481252 Γ fun a => Fin (n a + 1) × ι a
  have vA := k.w356495 Γ fun a => Fin (n a + 1) × ι a
  have init : w418122 (Γ.w427383 fun a => Fin (n a + 1) × ι a) fun z => ∀ l, z.2 (0, l) = s z.1 0 l := by
    have d := k.w398810 (Γ.w427383 fun a => Fin (n a + 1) × ι a) fun z => ι z.1
    have e : w063846 ((Γ.w427383 fun a => Fin (n a + 1) × ι a).w899098 fun z => ι z.1) fun w => (0 : Fin (n w.1.1 + 1)) := v597811 _ fun _ => rfl
    exact (k.w405410 (k.v685860 w636913 t) (k.eq (k.w156992 vA (k.w382937 (Γ.w427383 fun a => Fin (n a + 1) × ι a) fun z => ι z.1) (k.v908891 e d)) (k.w951490 h0 w636913)) :)
  have step : w418122 (Γ.w427383 fun a => Fin (n a + 1) × ι a) fun z => ∀ w : Fin (n z.1) × ι z.1,
      z.2 (w.1.succ, w.2) = ψ z.1 w.1 (fun l => z.2 (w.1.castSucc, l)) w.2 := by
    have w734432 := k.w382937 (Γ.w427383 fun a => Fin (n a + 1) × ι a) fun z => Fin (n z.1) × ι z.1
    obtain ⟨d1, d2⟩ := k.w794109 (k.w398810 (Γ.w427383 fun a => Fin (n a + 1) × ι a) fun z => Fin (n z.1) × ι z.1)
    have e1 := w458657 d1 (fun w => w.2.1.succ) .succ fun w => Fin.val_succ w.2.1
    have e2 := w458657 d1 (fun w => w.2.1.castSucc) .id fun _ => rfl
    have w694113 := w458657 d1 (fun w => (w.2.1 : ℕ)) .id fun _ => rfl
    have w922812 := k.w382937 ((Γ.w427383 fun a => Fin (n a + 1) × ι a).w899098 fun z => Fin (n z.1) × ι z.1) fun w => ι w.1.1
    have Y := k.w156992 vA (k.w871141 w734432 w922812)
      (k.v908891 (k.v409239 w922812 e2) (k.w398810 ((Γ.w427383 fun a => Fin (n a + 1) × ι a).w899098 fun z => Fin (n z.1) × ι z.1) fun w => ι w.1.1))
    have Z := k.w086876 (Γ := N Γ) (fun z => ι z.1) (k.v685860 (k.w382937 Γ fun _ => ℕ) t) hψ (k.v182749 (fun _ => ℕ) (k.w871141 w636913 w734432) w694113) Y d2
    exact (k.w405410 (k.v685860 w636913 (k.w504903 (k.w589363 hn) t)) (k.eq (k.w156992 vA w734432 (k.v908891 e1 d2)) Z) :)
  have m0 := k.w454046 (k.w382937 Γ ι) fun _ => Unit
  have m1 := k.w222759 (fun a => Fin (n a + 1) × ι a) m0
  have w066881 := k.v481252 (U (Γ.w899098 ι)) fun z => Fin (n z.1.1 + 1) × ι z.1.1
  have e1 := w458657 (k.v409239 (k.w871141 m0 w066881) hn) (fun z => Fin.last (n z.1.1.1)) .id fun _ => rfl
  have e2 := k.v409239 (k.w871141 (k.v665522 (Γ.w899098 ι)) w066881) (k.w398810 Γ ι)
  have A := k.w248713 (k.v685860 m0 w038260) (k.v817128 (k.w590779 m1 (k.v873474 init step)) (k.eq (k.v401834 w066881 (k.v910903 (Γ.w899098 ι))) (k.w156992 vA m1 (k.v908891 e1 e2))))
  exact v694194 A fun z => w517177 (n z.1.1) (s z.1.1) (ψ z.1.1) (hs z.1.1) (z.2 ()) z.1.2
theorem w597661 (hn : w417231 Γ n) (s : Γ.α → ℕ → ℂ) (ψ : Γ.α → ℕ → ℂ → ℂ) (h0 : w193074 Γ fun a => s a 0)
    (hψ : w193074 (U (N Γ)) fun z => ψ z.1.1 z.1.2 (z.2 ())) (hs : ∀ a m, s a (m + 1) = ψ a m (s a m)) : w193074 Γ fun a => s a (n a) :=
  (k.w156992 (k.w375814 (k.w753228 Γ) hn (fun a m _ => s a m) (fun a m y _ => ψ a m (y ())) (k.v401834 (k.w382937 Γ fun _ => Unit) h0 :)
    (k.v401834 (k.w382937 (U (N Γ)) fun _ => Unit) hψ :) fun a m => funext fun _ => hs a m) (k.mid Γ)
    (v597811 (Γ := Γ) (ι := fun _ => Unit) (fun _ => ()) fun _ => rfl) :)
theorem pow (hF : w193074 Γ F) (hn : w417231 Γ n) : w193074 Γ fun a => F a ^ n a :=
  k.w597661 hn (fun a m => F a ^ m) (fun a _ u => u * F a) (w130284 (k.v122109 Γ) fun _ => pow_zero _)
    (k.mul (k.v910903 (N Γ)) (k.w788783 (k.v401834 (k.w382937 Γ fun _ => ℕ) hF)) :) fun _ _ => pow_succ _ _
theorem v284890 (hn : w417231 Γ n) : w193074 Γ fun a => (n a : ℂ) :=
  k.w597661 hn (fun _ m => (m : ℂ)) (fun _ _ u => u + 1) (w130284 (k.v665726 Γ) fun _ => Nat.cast_zero)
    (k.add (k.v910903 (N Γ)) (k.v122109 (U (N Γ))) :) fun _ m => Nat.cast_succ m
theorem int {z : Γ.α → ℤ} (h : w063846 Γ z) : w193074 Γ fun a => (z a : ℂ) := by
  have a := k.num.2.1 Γ z h
  have b := k.w768951 (k.w265577 h (k.num.1 Γ _ _ a a).2.2.1) (k.v284890 a) (k.w301269 (k.v665726 Γ) (k.v284890 a))
  exact w130284 b fun a => w236938 (z a)
section
variable [∀ a, Fintype (ι a)] (t : w568236 Γ ι) {x : ∀ a, ι a → ℂ} (hx : w295602 Γ x)
include t hx
theorem ext (c : ℂ) (hc : w193074 (U (N Γ)) fun _ => c) : w193074 (N Γ) fun z => Function.extend cd (x z.1) (fun _ => c) z.2 := by
  have m0 := k.w454046 (k.w382937 Γ fun _ => ℕ) fun _ => Unit
  have m1 := k.w382937 (U (N Γ)) fun z => ι z.1.1
  have e1 := w458657 (k.w398810 (U (N Γ)) fun z => ι z.1.1) (fun w => cd w.2) .id fun _ => rfl
  have e := k.w265577 e1 (k.v409239 (k.w871141 (k.v665522 (N Γ)) m1) (k.w398810 Γ fun _ => ℕ))
  have A := k.v873474 (k.w405410 (k.v685860 m0 t) (k.v817128 e (k.eq (k.v401834 m1 (k.v910903 (N Γ))) (k.w951490 hx m0))))
    (k.v817128 (k.w405410 (k.v685860 m0 t) (k.v560486 e)) (k.eq (k.v910903 (N Γ)) hc))
  exact v694194 A fun z => w256482 inj (x z.1.1) c (z.2 ()) z.1.2
theorem v078602 : w193074 Γ fun a => ∑ i, x a i := by
  obtain ⟨b, m, hb, -, h⟩ := id t
  have A := k.w597661 (n := fun a => b (Γ.enc a)) ⟨b, hb, fun _ => rfl⟩ (fun a m => ∑ l ∈ Finset.range m, Function.extend cd (x a) (fun _ => 0) l)
    (fun a m u => u + Function.extend cd (x a) (fun _ => 0) m) (w130284 (k.v665726 Γ) fun _ => Finset.sum_range_zero _)
    (k.add (k.v910903 (N Γ)) (k.w788783 (k.ext t hx 0 (k.v665726 _))) :) fun _ _ => Finset.sum_range_succ _ _
  exact w130284 A fun a => sum_ext inj (x a) (h a).1
theorem v227210 : w193074 Γ fun a => ∏ i, x a i := by
  obtain ⟨b, m, hb, -, h⟩ := id t
  have A := k.w597661 (n := fun a => b (Γ.enc a)) ⟨b, hb, fun _ => rfl⟩ (fun a m => ∏ l ∈ Finset.range m, Function.extend cd (x a) (fun _ => 1) l)
    (fun a m u => u * Function.extend cd (x a) (fun _ => 1) m) (w130284 (k.v122109 Γ) fun _ => Finset.prod_range_zero _)
    (k.mul (k.v910903 (N Γ)) (k.w788783 (k.ext t hx 1 (k.v122109 _))) :) fun _ _ => Finset.prod_range_succ _ _
  exact w130284 A fun a => prod_ext inj (x a) (h a).1
theorem v480059 {φ : ∀ a, (ι a → ℂ) → ι a → ℂ} (hφ : w295602 (Γ.w427383 ι) fun z => φ z.1 z.2) (hn : w417231 Γ n) : w295602 Γ fun a => (φ a)^[n a] (x a) :=
  (k.w375814 t hn (fun a m => (φ a)^[m] (x a)) (fun a _ y => φ a y) hx (k.w951490 hφ (k.w222759 ι (k.w382937 Γ fun _ => ℕ)) :)
    fun a m => Function.iterate_succ_apply' (φ a) m (x a) :)
end
theorem opt {x : ∀ a, ι a → ℂ} (hx : w295602 Γ x) : w295602 Γ fun a (o : Option (ι a)) => o.elim 1 (x a) := by
  obtain ⟨R, r1, r2⟩ := v382633 (Γ := U (Γ.w899098 ι)) (Δ := U (Γ.w899098 fun a => Option (ι a))) rfl hx pp
  have p : w418122 (U (Γ.w899098 fun a => Option (ι a))) fun b => ((U (Γ.w899098 fun a => Option (ι a))).enc b).unpair.2 = 0 :=
    k.v780494 ⟨fun k => k.unpair.2 = 0, w044465, fun _ => Iff.rfl⟩
  have A := k.w780968 p (k.eq (k.v910903 (Γ.w899098 fun a => Option (ι a))) (k.v122109 _)) r1
  refine v694194 A ?_
  rintro ⟨⟨a, _ | i⟩, u⟩
  · exact v373408 (w182163 (c := Γ.enc a) rfl) Iff.rfl
  · have e := w248146 (c := Γ.enc a) (n := cd i) rfl
    exact v668974 e.1 (r2 ⟨⟨a, i⟩, u⟩ ⟨⟨a, some i⟩, u⟩ e.2 rfl)
theorem w315093 {x : ∀ a, ι a → ℂ} (hx : w295602 Γ x) {y : ∀ a, κ a → ℂ} (hy : w295602 Γ y) : w295602 Γ fun a => Sum.elim (x a) (y a) := by
  obtain ⟨R, r1, r2⟩ := v382633 (Γ := U (Γ.w899098 ι)) (Δ := U (Γ.w899098 fun a => ι a ⊕ κ a)) rfl hx w353116
  obtain ⟨S, s1, s2⟩ := v382633 (Γ := U (Γ.w899098 κ)) (Δ := U (Γ.w899098 fun a => ι a ⊕ κ a)) rfl hy w353116
  have p : w418122 (U (Γ.w899098 fun a => ι a ⊕ κ a)) fun b => ((U (Γ.w899098 fun a => ι a ⊕ κ a)).enc b).unpair.2 % 2 = 0 :=
    k.v780494 ⟨fun k => k.unpair.2 % 2 = 0, w855738, fun _ => Iff.rfl⟩
  have A := k.w780968 p r1 s1
  refine v694194 A ?_
  rintro ⟨⟨a, i | i⟩, u⟩
  · have e := w550556 (c := Γ.enc a) (n := cd i) rfl
    exact v373408 e.1 (r2 ⟨⟨a, i⟩, u⟩ ⟨⟨a, .inl i⟩, u⟩ e.2 rfl)
  · have e := w606975 (c := Γ.enc a) (n := cd i) rfl
    exact v668974 e.1 (s2 ⟨⟨a, i⟩, u⟩ ⟨⟨a, .inr i⟩, u⟩ e.2 rfl)
end K

theorem w780666 (mor : w419881.w688233.w596725) (w710044 : w419881.w688233.w109268) (w698839 : w419881.w688233.w512857) (num : w419881.w688233.w181703) : w419881.w688233.w662175 := by
  have k : K := ⟨mor, w710044, w698839, num⟩
  refine ⟨fun Γ F G hF hG => ⟨k.eq hF hG, k.add hF hG, k.mul hF hG, k.w301269 hF hG, fun n hn => k.pow hF hn, fun p _ hp => k.w768951 hp hF hG⟩,
    fun Γ z h => k.int h, fun Γ n h => k.v754230 h, ?_⟩
  intro Γ ι _ _ t x hx
  exact ⟨k.v078602 t hx, k.v227210 t hx, k.opt hx, fun κ _ y hy => k.w315093 hx hy, fun F hF => (k.w819471 t hF hx :), fun φ n hφ hn => k.v480059 t hx hφ hn⟩
end w419881.w933832
