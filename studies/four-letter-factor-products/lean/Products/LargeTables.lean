import Products.Data

namespace Products.Data
open Finite

set_option maxHeartbeats 10000000
set_option maxRecDepth 4000

def largeTab : Nat → Table
  | 1 => ⟨1, 0x0⟩
  | 2 => ⟨14, 0x3510⟩
  | 3 => ⟨32, 0x20072c0⟩
  | 4 => ⟨58, 0xea66508443c510⟩
  | 5 => ⟨68, 0xc36206401b4200156⟩
  | 6 => ⟨127, 0x1a10332210001c010020d81b80f0e81⟩
  | 7 => ⟨79, 0x687421040a0200367be⟩
  | 8 => ⟨122, 0x225b1da9501c3283986560cca12c104⟩
  | 9 => ⟨117, 0x1134b1f594a3aa4328f48c080a4e08⟩
  | 10 => ⟨136, 0x4441895f190b485a56e091d05304a8021c⟩
  | 11 => ⟨136, 0xd847013648a91213551514426d7c42446a⟩
  | 12 => ⟨181, 0x80a2ef088f2402d556b40880f08b3234ae52819a0a500⟩
  | 13 => ⟨188, 0xa4a12020ab0192ec424140519bdf3163c61080060050a75⟩
  | 14 => ⟨191, 0x3b5034c240501c0718d01af23850338decb608b1d1580c98⟩
  | 15 => ⟨190, 0x3c921a24b422641051122d8fd8920c8f8a920448d5080657⟩
  | 16 => ⟨303, 0x82ca499c58c488cb002cd1e81d31bd8918c61024b05170be696c620af50325a03840a845807⟩
  | 17 => ⟨214, 0xaf0e6025900e6504eca7f0814768081d9f36044162a1f1c321261⟩
  | 18 => ⟨255, 0x19c272780aa2e1172502911da031962266160d541ee98c0a21e89d8000bdb288⟩
  | 19 => ⟨252, 0x2d006cc128f19045000978480743b19603f16523a06b49e86c04f15e0b60c3⟩
  | 20 => ⟨318, 0x242aa005d4738b24271e5469aac985cb0e4c95290347a9c9870880843192c4001e135ec9ac9b4b1d⟩
  | 21 => ⟨260, 0x824c80ffb13064888376d75203d9804221527dc0d4ba1c5aa25806e1041bb2116⟩
  | 22 => ⟨307, 0x4026a02c7032e5518c52db4ac9d128862024044dcb482a4fd701c082031260377c2eaa06a3a69⟩
  | 23 => ⟨328, 0x2b98191c1226fd101ade18202019535113420b1e6f183c360ef80870081158955da713e80086a603c9⟩
  | 24 => ⟨358, 0x8903158822201e0634c475aaaf04301d993816e09c20d9db8919444cca400219a1d0706849fa4800587140981⟩
  | 25 => ⟨349, 0x1418060bdce356bd4e4a9ba0e8aebb2acb8529941b09008f9003d8900243920b0297017d00ac0c0904904444⟩
  | 26 => ⟨316, 0x81e0151894070f07a1bea8c80608971179abc3a83b5a5d9a8034214d03844a3901b5bca55892140⟩
  | 27 => ⟨362, 0x11a602e3c4f1834871a685c86570640a20551282ef4dda840161825c5c28104542141359f525394525126f15620⟩
  | 28 => ⟨380, 0xd72b1cd805800126833263a11c2f94c61966383c6060062218b207f09e10a7902120e766991350832081407b1e10dc0⟩
  | 29 => ⟨352, 0x1b5e521a091c0050500e32d049941b5a1a00389803466112018e20021a4c29525304689a4b56714a4b065a10⟩
  | 30 => ⟨354, 0x30d8150eb30547dc2010c1443884784f193224c476dd0f364155a0810a80fb87898418b7a1a8a1af9bc501f9e⟩
  | 31 => ⟨415, 0x29b2460c51e1402a650249283943208a3c9177292b4243b490b88824513158232907d9b290b243ab35413a9b804008c313c19e29⟩
  | 32 => ⟨392, 0x27c792e8c5afa191b08191a4a19114bc119349011503829979e0a5f0450594470204dc8da495000406e413a90ba15525a⟩
  | 33 => ⟨410, 0x209c075596f70740d9b32d1c4e4d3120a6036141115d5066c175c12353f7d250d8ec1a288c9350000078b4518a5fcf964932a54⟩
  | 34 => ⟨412, 0x9555200601140a3d8337ced2baaa505d0bb5052a1e00ed4642b518546b7ca56291507005c2180c4492f295203a415de18ce0e⟩
  | 35 => ⟨370, 0xef432216341032f4040b46b4326f9a1a318115b9ee4e2148685d446526840e580208f27c4018465609039008cbf0⟩
  | 36 => ⟨436, 0xc9f263063ecc89207108697a80f160b11238cf05c95805072930b88a2ca781703004224c37d1580c8f762003a4c33075346693271d292⟩
  | 37 => ⟨432, 0x114a22024016015459144b5e519209565a4e10ce2b80218a48d85980525e62c2711e3b1e3084038a705e608a1052689e211829d2401e⟩
  | 38 => ⟨412, 0x7146f10801e40113bfb49cb313b46b80cd2c7ff10340bd09402911cac7780844d7371184a44c201109ccc4244319c1b2013208d⟩
  | 39 => ⟨442, 0x38ac355b617d0b6795008495e080c10da6509d7804130ca0f80c486319035218069f7e0e116c1724d9c0403023478c67a33e92122f12197⟩
  | 40 => ⟨490, 0x64a900145f0840491f7690c6c2c401e8e6903511ce015144b91c26992b6dce41d897b8d64c01693c8ae283e44513e721043c504038ec39341553bc7813⟩
  | 41 => ⟨418, 0x3bd26752ccad3072d329071ca55044810b60e506d98d0726b87401d21dde000154023541705c9234294008c0086414a03a4d80819⟩
  | 42 => ⟨458, 0x233084999910c2c84994327168384983543361a031445327a00f9f4e30380e515927411035668aa14ec00202d928e00e980cf8a44554de37400⟩
  | 43 => ⟨482, 0xbb73a187481220ad85a03016198675d58d7046110cadb1d575a851458c08b63920222cc02690414740b5a0510842b620894e3ab404d690266596a22a⟩
  | 44 => ⟨434, 0x44882967143114e01442450e7ad0085168e57a254229c3ed4141f16c3831420214c11f2c1a0e0fe220e30ced0e0045e9a09eb0d82805⟩
  | 45 => ⟨560, 0x6a1463924a4c01d4099a0a0e038402586808614010503bd01adc78541a1c49062b027108528209462294090c2198781c11506852305e1bd24b1248487b1e6316388623163950⟩
  | 46 => ⟨462, 0xe120136d5250b6592c15297e3890460208cc4a232985934885f4472175003ca0067b24879780b16782afe988c811247461982b585424412a87b⟩
  | 47 => ⟨518, 0xc103e115c542089100e713c01801d4175081045c2b430858e50c19c34077603d8bf95b108922f472828c43a0d4bf143c185845ef2056ffd1134529784232d2f4⟩
  | 48 => ⟨466, 0x1080412643ad0c8bc3c416883c307261e53190fbd045867422280441481117aca2484f6e0930a5082002a9e1630ee295a6222086dd3ecc80d6551⟩
  | 49 => ⟨578, 0x9a10142707de1b0de520448b745d26c5bc2805d012b435804c066c82a8a035a0115b81a48bbd00a08428014419840441716571403e865289d0061c3c81eb451a834380ddbb8b1517⟩
  | 50 => ⟨446, 0x2c0ff1ee8086014a20ac61d599d1c20c13891c3152294218944e1eedd198ef05e599c9c235c1670c5a25f181214d362003ea2904c572d603⟩
  | 51 => ⟨576, 0x3d0401a410433400206204a000c215002d6605a590832d00290704808045310035470124004695003147052590c189000d2205a180c0a1003566052010c091003c64050190c3150⟩
  | 52 => ⟨476, 0x491de641d5080b3d1db9227900535b00447f23d1c929c8112248290589632258d0288876e10290d390321e2570e218536174864992481e44214982f⟩
  | 53 => ⟨572, 0xc8d04614314a62241ba200a28914dd30059e109b7061538a186159e600114c53215968c8c5f4f05842b41aad52492be1afe9190a0120032c885062c91c5a7409706ba8570b41b58⟩
  | 54 => ⟨546, 0x118e43ab3a44c2a4298f0a768c744d20904de0f0993007564021220104716032b610ee4170999a4041332d1d8508808a0605886f86cb3c48527534e186550b21ea6a20316⟩
  | 55 => ⟨518, 0x194c1ba26082b155a43941486376da82c27ac105b7454f6c481819ba122e605248040422cf255524048084b088218de3d70a312254411206613f4d603403ce5597⟩
  | 56 => ⟨586, 0x37610a2c83e35e25472716515fd710b5c5700a735822dd09c0020f26784104a6151099f19450b0008dd419073003103203bd8a906e088c39088b3f010994e71f25134d62d033084bd50⟩
  | 57 => ⟨558, 0x379554d218003732882f0561f825813c1749ee1a134f68c8069948c423904685ce0318694b140f6444281a263a47bd26e7381f50310790943e101088980aca514ae31884d164⟩
  | _ => ⟨1,0⟩

def largeTest (p : Nat) := passes 4 76 p (p/2) large (largeTab p)

private theorem h1 : largeTest 1 = true := by decide +kernel
private theorem h2 : largeTest 2 = true := by decide +kernel
private theorem h3 : largeTest 3 = true := by decide +kernel
private theorem h4 : largeTest 4 = true := by decide +kernel
private theorem h5 : largeTest 5 = true := by decide +kernel
private theorem h6 : largeTest 6 = true := by decide +kernel
private theorem h7 : largeTest 7 = true := by decide +kernel
private theorem h8 : largeTest 8 = true := by decide +kernel
private theorem h9 : largeTest 9 = true := by decide +kernel
private theorem h10 : largeTest 10 = true := by decide +kernel
private theorem h11 : largeTest 11 = true := by decide +kernel
private theorem h12 : largeTest 12 = true := by decide +kernel
private theorem h13 : largeTest 13 = true := by decide +kernel
private theorem h14 : largeTest 14 = true := by decide +kernel
private theorem h15 : largeTest 15 = true := by decide +kernel
private theorem h16 : largeTest 16 = true := by decide +kernel
private theorem h17 : largeTest 17 = true := by decide +kernel
private theorem h18 : largeTest 18 = true := by decide +kernel
private theorem h19 : largeTest 19 = true := by decide +kernel
private theorem h20 : largeTest 20 = true := by decide +kernel
private theorem h21 : largeTest 21 = true := by decide +kernel
private theorem h22 : largeTest 22 = true := by decide +kernel
private theorem h23 : largeTest 23 = true := by decide +kernel
private theorem h24 : largeTest 24 = true := by decide +kernel
private theorem h25 : largeTest 25 = true := by decide +kernel
private theorem h26 : largeTest 26 = true := by decide +kernel
private theorem h27 : largeTest 27 = true := by decide +kernel
private theorem h28 : largeTest 28 = true := by decide +kernel
private theorem h29 : largeTest 29 = true := by decide +kernel
private theorem h30 : largeTest 30 = true := by decide +kernel
private theorem h31 : largeTest 31 = true := by decide +kernel
private theorem h32 : largeTest 32 = true := by decide +kernel
private theorem h33 : largeTest 33 = true := by decide +kernel
private theorem h34 : largeTest 34 = true := by decide +kernel
private theorem h35 : largeTest 35 = true := by decide +kernel
private theorem h36 : largeTest 36 = true := by decide +kernel
private theorem h37 : largeTest 37 = true := by decide +kernel
private theorem h38 : largeTest 38 = true := by decide +kernel
private theorem h39 : largeTest 39 = true := by decide +kernel
private theorem h40 : largeTest 40 = true := by decide +kernel
private theorem h41 : largeTest 41 = true := by decide +kernel
private theorem h42 : largeTest 42 = true := by decide +kernel
private theorem h43 : largeTest 43 = true := by decide +kernel
private theorem h44 : largeTest 44 = true := by decide +kernel
private theorem h45 : largeTest 45 = true := by decide +kernel
private theorem h46 : largeTest 46 = true := by decide +kernel
private theorem h47 : largeTest 47 = true := by decide +kernel
private theorem h48 : largeTest 48 = true := by decide +kernel
private theorem h49 : largeTest 49 = true := by decide +kernel
private theorem h50 : largeTest 50 = true := by decide +kernel
private theorem h51 : largeTest 51 = true := by decide +kernel
private theorem h52 : largeTest 52 = true := by decide +kernel
private theorem h53 : largeTest 53 = true := by decide +kernel
private theorem h54 : largeTest 54 = true := by decide +kernel
private theorem h55 : largeTest 55 = true := by decide +kernel
private theorem h56 : largeTest 56 = true := by decide +kernel
private theorem h57 : largeTest 57 = true := by decide +kernel

theorem largeValid (p : Nat) (h0 : 0 < p) (hm : p ≤ 57) : largeTest p = true := by
  by_cases e : p = 1
  · subst p; exact h1
  by_cases e : p = 2
  · subst p; exact h2
  by_cases e : p = 3
  · subst p; exact h3
  by_cases e : p = 4
  · subst p; exact h4
  by_cases e : p = 5
  · subst p; exact h5
  by_cases e : p = 6
  · subst p; exact h6
  by_cases e : p = 7
  · subst p; exact h7
  by_cases e : p = 8
  · subst p; exact h8
  by_cases e : p = 9
  · subst p; exact h9
  by_cases e : p = 10
  · subst p; exact h10
  by_cases e : p = 11
  · subst p; exact h11
  by_cases e : p = 12
  · subst p; exact h12
  by_cases e : p = 13
  · subst p; exact h13
  by_cases e : p = 14
  · subst p; exact h14
  by_cases e : p = 15
  · subst p; exact h15
  by_cases e : p = 16
  · subst p; exact h16
  by_cases e : p = 17
  · subst p; exact h17
  by_cases e : p = 18
  · subst p; exact h18
  by_cases e : p = 19
  · subst p; exact h19
  by_cases e : p = 20
  · subst p; exact h20
  by_cases e : p = 21
  · subst p; exact h21
  by_cases e : p = 22
  · subst p; exact h22
  by_cases e : p = 23
  · subst p; exact h23
  by_cases e : p = 24
  · subst p; exact h24
  by_cases e : p = 25
  · subst p; exact h25
  by_cases e : p = 26
  · subst p; exact h26
  by_cases e : p = 27
  · subst p; exact h27
  by_cases e : p = 28
  · subst p; exact h28
  by_cases e : p = 29
  · subst p; exact h29
  by_cases e : p = 30
  · subst p; exact h30
  by_cases e : p = 31
  · subst p; exact h31
  by_cases e : p = 32
  · subst p; exact h32
  by_cases e : p = 33
  · subst p; exact h33
  by_cases e : p = 34
  · subst p; exact h34
  by_cases e : p = 35
  · subst p; exact h35
  by_cases e : p = 36
  · subst p; exact h36
  by_cases e : p = 37
  · subst p; exact h37
  by_cases e : p = 38
  · subst p; exact h38
  by_cases e : p = 39
  · subst p; exact h39
  by_cases e : p = 40
  · subst p; exact h40
  by_cases e : p = 41
  · subst p; exact h41
  by_cases e : p = 42
  · subst p; exact h42
  by_cases e : p = 43
  · subst p; exact h43
  by_cases e : p = 44
  · subst p; exact h44
  by_cases e : p = 45
  · subst p; exact h45
  by_cases e : p = 46
  · subst p; exact h46
  by_cases e : p = 47
  · subst p; exact h47
  by_cases e : p = 48
  · subst p; exact h48
  by_cases e : p = 49
  · subst p; exact h49
  by_cases e : p = 50
  · subst p; exact h50
  by_cases e : p = 51
  · subst p; exact h51
  by_cases e : p = 52
  · subst p; exact h52
  by_cases e : p = 53
  · subst p; exact h53
  by_cases e : p = 54
  · subst p; exact h54
  by_cases e : p = 55
  · subst p; exact h55
  by_cases e : p = 56
  · subst p; exact h56
  by_cases e : p = 57
  · subst p; exact h57
  omega

end Products.Data
