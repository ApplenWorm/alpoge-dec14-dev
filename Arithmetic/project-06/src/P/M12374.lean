module
public import P.M78429
public import P.M32997

@[expose] public section

namespace w439130.V.w214750
open w439130.V.w618655 w439130.V.w618655.Field w439130.V.w618655.w798481 v126221 v518328 v131027 w772755 v879065
variable {G : ℕ → ℕ}

def w771794 (G : ℕ → ℕ) : Prop := v074912.v602443 G ∧ v074912.w199437 G ∧ w332159 G ∧ w747220 G ∧ w284779 G ∧
  w364625 G ∧ w921464 G ∧ w659887 G ∧ w632519 G ∧ w626318 G

def w549571 : Prop := ∀ G G', v383889 4 G G' → w333841 G → w771794 G'

def v349236 (G : ℕ → ℕ) : Prop := w771794 G ∧ w189488 G ∧ w964797 G ∧ w995808 G ∧ w857359 G ∧
  w224376 G ∧ w822673 G ∧ w890630 G ∧ w936845 G ∧ w870039 G ∧
  w248512 G ∧ w501200 G ∧ w828372 G ∧ w194035 G ∧ w276188 G ∧ w394232 G

def w236774 (G : ℕ → ℕ) : Prop := w291154 G G ∧ w965511 G G ∧ w622430 G G

structure w997902 : Prop where
  dual : w866641
  w543663 : w850248.w248227
  ext : w850248.w469660
  expansion : w564828.v786994.w306177
  w204647 : w564828.v786994.w283361
  w473136 : w564828.v786994.w416564
  w683356 : w564828.v131027.w110534
  bracket : w564828.w476389
  w215121 : w564828.w312441
  short : w564828.w503090
  wronskian : w564828.w772755.v452639
  simple : v651840.w157996
  w560302 : v651840.w691154
  w305471 : v651840.w878579
  closure : v651840.w995348
  above : w564828.v879065.w735649
  rankOne : w564828.v879065.w623690
  compare : v665907.w639977
  le : v665907.w472291
  sum : w874488.w739761
  count : w874488.w919304
  etale : w955944
  tangent : w116457

structure w170867 : Prop where
  mono : w625587
  values : w644813
  lift : w030355
  cut : w738751
  w667821 : w236859
  next : w472981
  kernel : w024726
  relative : w163626
  push : w195886
  w810432 : w585111
  root : w082989
  minpoly : w240355
  w363672 : w372726
  factor : w382002
  simple : w900626
  extend : w285942
  transfer : w085989
  w814347 : w638840
  w151690 : w911939
  expansion : w709367
  pivot : w538493
  w483221 : w368494
  w743221 : w955727
  w072832 : w552939
  w412403 : w433469
  w481695 : w985666
  w215121 : w496314
  w464261 : w864908
  level : w406620
  dichotomy : w948294
  commuting : w181169
  wronskian : w671460
  w395860 : w553378
  w836501 : w890596
  degree : w102515
  w499241 : w324656
  w357013 : w546854
  w045661 : w881289
  leading : w219670
  order : w352357
  w926195 : w727071
  w543663 : w212915
  split : w203980
  gate : w560557
  quotient : w908092
  space : w443164
  w719260 : w115899
  w211600 : w446897
  sum : w668433

structure w198663 : Prop where
  level : w041461
  adjoin : w157621
  w799321 : w147977
  height : w568404
  mono : w485187
  step : w859125
  w481695 : w910214
  free : w165741
  w842031 : w564004
  pole : w648150
  w719260 : w085908
  base : w120421
  minpoly : w082413
  w977238 : w211310
  frames : w650923
  quot : w371291
  w982453 : w485820
  field : w771891
  w135156 : w157843
  w342749 : w810656

theorem w894560 (k : w997902) (s : w170867) (h₀ : w767388 G) (w413949 : w855058 G^[99 ^ 0] w771794) :
    w855058 (w126701^[4] G) v349236 := by
  have h₁ := h₀.w126701
  have h₂ := h₁.w126701
  have h₃ := h₂.w126701
  have w592866 := s.w743221 k.w683356
  have wr := s.wronskian k.wronskian
  have va := h₀.w858901 0 fun _ h => s.values _ _ h (w413949.at h₀ 0).1 (w413949.at h₀ 0).2.2.1
  have ch := h₀.w858901 0 fun _ h => s.w667821 k.dual s.lift k.etale _ _ h (w413949.at h₀ 0).1
  have w733626 := h₀.w858901 0 fun _ h => s.next s.cut _ _ h (w413949.at h₀ 0).2.2.1
  have ke := h₀.w858901 0 fun _ h => s.kernel _ _ h (w413949.at h₀ 0).2.2.1
  have w485201 := h₀.w858901 1 fun _ h => s.relative _ _ h (ke.at h₀ 1)
  have pu := h₀.w858901 2 fun _ h => s.push k.w543663 k.expansion _ _ h (w413949.at h₀ 2).1 (va.at h₀ 2) (w485201.at h₀ 2)
  have ce := h₀.w858901 0 fun _ h => s.w810432 _ _ h
  have w723876 := h₀.w858901 0 fun _ h => s.root _ _ h (w413949.at h₀ 0).1
  have mp := h₀.w858901 0 fun _ h => s.minpoly _ _ h (w413949.at h₀ 0).1
  have fa := h₀.w858901 1 fun _ h => s.factor _ _ h (w413949.at h₀ 1).1 (w723876.at h₀ 1)
  have w302158 := h₀.w858901 2 fun _ h => s.simple k.w543663 _ _ h (w413949.at h₀ 2).1 (ce.at h₀ 2) (w723876.at h₀ 2) (fa.at h₀ 2)
  have w326395 := h₀.w858901 0 fun _ h => s.transfer _ _ h (w413949.at h₀ 0).1 (w413949.at h₀ 0).2.2.2.2.2.2.1
  have w165243 := h₀.w858901 0 fun _ h => s.pivot _ _ h
  have w517334 := h₀.w858901 1 fun _ h => s.w483221 _ _ h (w165243.at h₀ 1)
  have de := h₀.w858901 0 fun _ h => s.w072832 k.expansion _ _ h (w413949.at h₀ 0).1 (w413949.at h₀ 0).2.1
  have w170323 := h₀.w858901 1 fun _ h => s.w412403 k.w683356 k.expansion _ _ h (w413949.at h₀ 1).1 (va.at h₀ 1) (de.at h₀ 1)
  have w855738 := h₀.w858901 2 fun _ h =>
    s.w481695 k.expansion k.ext w592866 _ _ h (w413949.at h₀ 2).1 (de.at h₀ 2) (w170323.at h₀ 2) (w517334.at h₀ 2).2.2
  have cs := h₀.w858901 1 fun _ h => s.w215121 k.expansion k.bracket k.w215121 _ _ h (w413949.at h₀ 1).1 (de.at h₀ 1)
  have cg := h₀.w858901 2 fun _ h => s.w464261 k.w683356 w592866 k.bracket _ _ h (w413949.at h₀ 2).1 (va.at h₀ 2) (de.at h₀ 2)
    (w170323.at h₀ 2) (w517334.at h₀ 2).1 (w517334.at h₀ 2).2.1
  have w845117 := h₀.w858901 2 fun _ h => s.dichotomy k.w683356 k.short _ _ h (w413949.at h₀ 2).1 (de.at h₀ 2) (w170323.at h₀ 2)
  have w246440 := h₀.w858901 1 fun _ h => s.commuting k.expansion _ _ h (w413949.at h₀ 1).1 (va.at h₀ 1) (de.at h₀ 1)
  have dg := h₀.w858901 1 fun _ h => s.degree _ _ h (w413949.at h₀ 1).1 (de.at h₀ 1)
  have w833695 := h₀.w858901 2 fun _ h => s.w499241 _ _ h (va.at h₀ 2) (de.at h₀ 2) (dg.at h₀ 2)
  have w161593 := h₀.w858901 2 fun _ h => s.w357013 k.w683356 w592866 _ _ h (w170323.at h₀ 2)
  have fd := h₀.w858901 0 fun _ h => s.w543663 k.w543663 k.expansion _ _ h (w413949.at h₀ 0).1
  have sd := h₀.w858901 0 fun _ h => s.split k.expansion _ _ h (w413949.at h₀ 0).1
  have sg := h₀.w858901 3 fun _ h => s.gate s.mono k.dual k.w204647 k.w473136 _ _ h (w413949.at h₀ 3).1 (va.at h₀ 3)
    (ce.at h₀ 3) (pu.at h₀ 3) (w413949.at h₀ 3).2.2.2.2.1
  have w654577 := h₀.w858901 1 fun _ h => s.w719260 k.dual k.ext s.lift _ _ h (w413949.at h₀ 1).1 (w723876.at h₀ 1)
  have cf := h₀.w858901 0 fun _ h =>
    s.w211600 k.dual k.ext k.compare _ _ h (w413949.at h₀ 0).1 (w413949.at h₀ 0).2.2.1 (w413949.at h₀ 0).2.2.2.2.2.1
  have w582664 := h₀.w858901 0 fun _ h => s.sum k.above k.rankOne _ _ h
  have w085426 := h₁.w049585 fun _ h => s.w363672 k.simple k.w560302 k.w305471 _ _ h ((w413949.next h₀).at h₁ 0).1
    ((w723876.next h₀).at h₁ 0) ((mp.next h₀).at h₁ 0)
  have wo := h₀.w049585 fun _ h => s.w395860 _ _ h (w413949.at h₀ 0).1
  have i₁ := w413949.next h₀
  have io := h₁.w858901 0 fun _ h => s.w836501 k.expansion wr _ _ h (i₁.at h₁ 0).1 (wo.at h₁ 0)
  have w605533 := h₁.w858901 0 fun _ h => s.w045661 k.w683356 s.level _ _ h (i₁.at h₁ 0).1 ((va.next h₀).at h₁ 0)
    ((de.next h₀).at h₁ 0) ((w170323.next h₀).at h₁ 0) (wo.at h₁ 0)
  have w836701 := h₁.w858901 1 fun _ h => s.order k.w683356 s.leading _ _ h (i₁.at h₁ 1).1 ((va.next h₀).at h₁ 1)
    ((de.next h₀).at h₁ 1) ((w170323.next h₀).at h₁ 1) (wo.at h₁ 1) (w605533.at h₁ 1)
  have two : ∀ {P i}, w855058 G^[99 ^ i] P → i ≤ 99 → w855058 (w126701 (w126701 G))^[99 ^ 0] P := fun h hi => (h.next h₀ hi).next h₁
  have three : ∀ {P i}, w855058 G^[99 ^ i] P → i ≤ 99 → w855058 (w126701 (w126701 (w126701 G)))^[99 ^ 0] P :=
    fun h hi => (two h hi).next h₂
  have i₂ := i₁.next h₁
  have i₃ := i₂.next h₂
  have al := h₂.w049585 fun _ h => s.w926195 wr _ _ h (i₂.at h₂ 0).1 ((two va (by norm_num)).at h₂ 0)
    ((two w170323 (by norm_num)).at h₂ 0) ((wo.next h₁).at h₂ 0) ((two w246440 (by norm_num)).at h₂ 0) ((io.next h₁).at h₂ 0)
    ((two w833695 (by norm_num)).at h₂ 0) ((two w161593 (by norm_num)).at h₂ 0) ((w836701.next h₁).at h₂ 0)
  have ex := h₂.w049585 fun _ h => s.extend _ _ h (w085426.at h₂ 0) ((two w302158 (by norm_num)).at h₂ 0)
  have le := h₂.w858901 0 fun _ h => s.expansion k.ext k.closure s.w814347 _ _ h (i₂.at h₂ 0).1
    ((two ce (by norm_num)).at h₂ 0) (w085426.at h₂ 0) ((two w326395 (by norm_num)).at h₂ 0)
  have lp := h₃.w858901 0 fun _ h => s.w151690 k.w543663 k.ext k.closure s.w814347 _ _ h (i₃.at h₃ 0).1
    ((three ce (by norm_num)).at h₃ 0) (ex.at h₃ 0) ((three w326395 (by norm_num)).at h₃ 0)
  have lq := h₃.w858901 1 fun _ h => s.quotient _ _ h (i₃.at h₃ 1).1 ((three va (by norm_num)).at h₃ 1)
    ((three de (by norm_num)).at h₃ 1) ((three w170323 (by norm_num)).at h₃ 1) ((three fd (by norm_num)).at h₃ 1)
    ((three sd (by norm_num)).at h₃ 1) (lp.at h₃ 1)
  have w222901 := h₃.w858901 2 fun _ h => s.space s.mono k.w683356 _ _ h ((three va (by norm_num)).at h₃ 2)
    ((three w170323 (by norm_num)).at h₃ 2) ((three fd (by norm_num)).at h₃ 2) ((three sg (by norm_num)).at h₃ 2)
    (lq.at h₃ 2)
  intro G' hG
  have four : ∀ {P i}, w855058 G^[99 ^ i] P → i ≤ 99 → P G' := fun h hi => ((three h hi).next h₃) _ hG
  exact ⟨four w413949 (by norm_num), four va (by norm_num), four ch (by norm_num), four w733626 (by norm_num),
    four de (by norm_num), four w170323 (by norm_num), four cs (by norm_num), four w855738 (by norm_num), four cg (by norm_num),
    four w845117 (by norm_num), (al.next h₃) _ hG, (w222901.next h₃) _ hG, four w654577 (by norm_num), four cf (by norm_num),
    ((le.next h₂).next h₃) _ hG, four w582664 (by norm_num)⟩

theorem w218304 (t : w198663) (h : w767388 G) (loc : w855058 G v349236) : v258121 (w126701 G) (w126701^[3] G)^[99 ^ 0] :=
  have l := loc _ h.w464388
  t.adjoin _ (w126701^[2] G) _ ⟨h.w812168 2, fun _ => le_rfl⟩ (t.level _ _ ⟨h.w126701, fun _ => le_rfl⟩ l.2.2.1 l.2.2.2.1)

theorem w149455 (h : w767388 G) (i : ℕ) {G' : ℕ → ℕ} (hG : ∀ b, (w126701^[3] G)^[99 ^ (i + 1)] b ≤ G' b) :
    w199544 G (w126701 G) (w126701^[3] G)^[99 ^ i] G' :=
  ⟨v383889.lift (i := 0) ⟨h, fun _ => le_rfl⟩,
    fun b => (h.w375972 1 2 b).trans ((h.w812168 3).w991492 (Nat.zero_le i) b), (h.w812168 3).w059522 i hG⟩

theorem w308749 (k : w997902) (s : w170867) (t : w198663) (h : w767388 G) (loc : w855058 G v349236) :
    w855058 (w842031 G) fun G' => w139311 G' fun _ => True := by
  have step : ∀ {G}, w767388 G → w855058 G v349236 → w286896 G (w126701^[3] G)^[99 ^ 1] := fun h loc =>
    have ⟨⟨la, _, he, _⟩, va, _, _, de, w170323, cs, w855738, cg, _⟩ := loc _ fun _ => le_rfl
    t.step s.mono (t.w799321 k.expansion k.ext) (t.height k.w683356) s.level _ _ _ _ (w149455 h 0 fun _ => le_rfl)
      la he va de w170323 cs w855738 cg (w218304 t h loc)
  have top : ∀ n b, (w126701^[3] (w126701^[4 * n] G))^[99 ^ (1 + 1)] b ≤ w126701^[4 * n + 4] G b := fun n b => by
    rw [Nat.add_comm (4 * n), Function.iterate_add_apply]
    exact ((h.w812168 _).w812168 3).w111181 (by norm_num) b
  have up : ∀ n, w855058 (w126701^[4 * n] G) v349236 := fun n _ hG => loc _ fun b => by
    have := h.w375972 0 (4 * n) b
    rw [Nat.zero_add] at this
    exact this.trans (hG b)
  have below : ∀ n, w664388 (w126701^[4 * n] G) n := fun n => by
    induction n with
    | zero => exact fun _ _ _ _ _ _ _ hr => absurd hr (Nat.not_lt_zero _)
    | succ n ih =>
      obtain ⟨-, va, -, -, -, -, -, w855738, -, w845117, al, w222901, -⟩ := up n _ fun _ => le_rfl
      exact t.w481695 s.mono n _ _ _ _ (w149455 (h.w812168 _) 1 (top n)) va w845117 (t.mono _ w855738) al w222901
        (step (h.w812168 _) (up n)) ih
  refine (t.w842031 s.mono G h).2.2 fun n => ?_
  obtain ⟨-, va, -, -, -, -, -, -, -, w845117, -⟩ := up n _ fun _ => le_rfl
  exact t.free s.mono k.expansion n _ _ _ _ (w149455 (h.w812168 _) 1 (top n)) va w845117 (step (h.w812168 _) (up n)) (below n)

theorem w059877 {P : (ℕ → ℕ) → Prop} (h : w855058 G P) : w855058 G^[99 ^ 0] P := h

theorem w577203 {P : (ℕ → ℕ) → Prop} (hG : w767388 G) (h : w855058 G P) (n : ℕ) : w855058 (w126701^[n] G) P :=
  fun _ h' => h _ fun b => (Nat.zero_add n ▸ hG.w375972 0 n b :).trans (h' b)

theorem w510671 (k : w997902) (s : w170867) (t : w198663) (h : w767388 G) (loc : w855058 G v349236)
    (free : w139311 G fun _ => True) : w980052 (w126701^[3 + 1] G) := by
  have h₃ := h.w812168 3
  have pole : w830295 (w126701^[3] G)^[99 ^ (0 + 1)] :=
    t.pole s.mono k.ext k.w683356 s.level _ _ _ _ (w149455 h 0 fun _ => le_rfl) (loc _ fun _ => le_rfl).1.1
      (loc _ fun _ => le_rfl).2.1 free (w218304 t h loc)
  obtain ⟨⟨la, -⟩, va, -, -, -, -, -, -, -, -, -, -, -, cf, le, w582664⟩ := (w059877 (w577203 h loc 3)).at h₃ (0 + 1)
  rw [Function.iterate_succ_apply']
  exact t.w719260 s.mono _ _ (h₃.w059522 (0 + 1) (h₃.w111181 (by norm_num))) la va cf le pole w582664

theorem w827446 (k : w997902) (s : w170867) (t : w198663) (h : w767388 G) (loc : w855058 G v349236)
    (w719260 : w980052 G) : w990610 (w126701^[3 + 1] G) := by
  obtain ⟨⟨la, -, -, ta, -⟩, -, -, -, -, -, -, -, -, -, -, -, w654577, -⟩ := loc _ fun _ => le_rfl
  rw [Function.iterate_succ_apply']
  exact t.w977238 s.mono t.base t.minpoly k.tangent _ _ _ _ (w149455 h 0 ((h.w812168 3).w111181 (by norm_num)))
    la ta w654577 w719260 (w218304 t h loc)

theorem w846923 (k : w997902) (t : w198663) (h : w767388 G) (loc : w855058 G v349236) (w733006 : w990610 G) :
    w236774 (w126701 G) := by
  have w413949 : w855058 G^[99 ^ 0] w771794 := fun _ h' => (loc _ h').1
  have fr := h.w858901 0 fun _ h' => t.frames k.le _ _ h' (w413949.at h 0).2.2.1 (w413949.at h 0).2.2.2.1 w733006
  have w814766 := h.w858901 1 fun _ h' => t.quot _ _ h' (w413949.at h 1).2.2.1 (fr.at h 1)
  have tm := h.w858901 2 fun _ h' => t.w982453 _ _ h' (w814766.at h 2)
  have w511031 := h.w858901 1 fun _ h' => t.field _ _ h' (w413949.at h 1).1 (w413949.at h 1).2.2.2.2.2.2.2.2.1 (fr.at h 1)
  have w985925 := h.w858901 2 fun _ h' => t.w135156 k.sum k.count _ _ h' (w413949.at h 2).1 (w413949.at h 2).2.2.2.2.2.2.2.1
    (w413949.at h 2).2.2.2.2.2.2.2.2.2 (w511031.at h 2)
  exact ⟨fr _ (h.w111181 (by norm_num)), tm _ (h.w111181 (by norm_num)),
    t.w342749 k.dual k.ext _ (w985925 _ (h.w111181 (by norm_num)))⟩

theorem w416964 (k : w997902) (s : w170867) (t : w198663) (base : w563477) (w505422 : w549571)
    {B w949398 : ℕ → ℕ} (w166170 : w109773 B) (pass : w872128 w949398) : w236774 (w237634 B w949398) := by
  obtain ⟨h₀, hc⟩ := base B w949398 w166170 pass
  have w222408 : ∀ {α : Type} (f : α → α) x, f^[8] x = f^[4] (f^[4] x) := fun _ _ => rfl
  have nine : ∀ {α : Type} (f : α → α) x, f^[9] x = f (f^[3 + 1] (f^[3 + 1] x)) := fun _ _ => rfl
  rw [w237634, w222408, nine]
  generalize w347205 B w949398 = G at h₀ hc
  have w413949 : w855058 (w126701^[4] G) w771794 := fun _ h => w505422 _ _ ⟨h₀, h⟩ hc
  have loc := w894560 k s (h₀.w812168 4) (w059877 w413949)
  have h₈ := (h₀.w812168 4).w812168 4
  obtain ⟨hC, hle, -⟩ := t.w842031 s.mono _ h₈
  have free := w308749 k s t h₈ loc _ fun _ => le_rfl
  replace loc : w855058 (w842031 (w126701^[4] (w126701^[4] G))) v349236 := fun _ h => loc _ fun b => (hle b).trans (h b)
  exact w846923 k t ((hC.w812168 _).w812168 _) (w577203 (hC.w812168 _) (w577203 hC loc _) _)
    (w827446 k s t (hC.w812168 _) (w577203 hC loc _) (w510671 k s t hC loc free))

end w439130.V.w214750
