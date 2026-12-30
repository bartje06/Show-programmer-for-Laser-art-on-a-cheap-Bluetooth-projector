<p align="center">
  <img src="docs/hero.svg" alt="Laser Control: program light shows for a cheap Bluetooth laser projector" width="100%">
</p>

<p align="center">
  <img alt="Platform: Windows 10 and 11" src="https://img.shields.io/badge/Windows-10%20%7C%2011-2ee6ff?style=for-the-badge&labelColor=0b0e1c">
  <img alt="Python 3.11 or newer" src="https://img.shields.io/badge/Python-3.11%2B-ffd93b?style=for-the-badge&labelColor=0b0e1c">
  <img alt="Bluetooth Low Energy" src="https://img.shields.io/badge/Bluetooth-LE-4d7dff?style=for-the-badge&labelColor=0b0e1c">
  <img alt="Runs locally, no cloud" src="https://img.shields.io/badge/Cloud-none-39ff88?style=for-the-badge&labelColor=0b0e1c">
  <a href="LICENSE"><img alt="MIT license" src="https://img.shields.io/badge/License-MIT-e65cff?style=for-the-badge&labelColor=0b0e1c"></a>
</p>

<p align="center">
  <b><a href="#quick-start">Quick start</a></b> ·
  <b><a href="#what-you-can-do">Features</a></b> ·
  <b><a href="#countdown-to-midnight">New Year's Eve</a></b> ·
  <b><a href="#how-it-works">How it works</a></b> ·
  <b><a href="#troubleshooting">Troubleshooting</a></b> ·
  <b><a href="#safety">Safety</a></b>
</p>

You bought a cheap RGB party laser, and it only works with a phone app. **Laser Control** replaces that app with a real show editor on your PC. Put text, emoji, drawings and moving figures on a timeline, line them up with your music, and press space.

It runs on your own computer and talks straight to the laser over Bluetooth. No account, no cloud. The phone link is off until you switch it on, and only works inside your own network.

<p align="center">
  <img src="docs/countdown.gif" alt="Simulation of the countdown: a clock, the numbers 10 to 1, a burst and 2027" width="640"><br>
  <sub>The last seconds of the built-in countdown show. Simulated from the same lines that go to the laser.</sub>
</p>

## What you can do

<table>
<tr>
<td width="50%" valign="top">

### 🎬 Program a show
Drag, cut, copy, stretch and recolor blocks on a timeline. Zoom in on the waveform and snap to the beat.

### 🎵 Use your own music
Add several songs, up to 60 minutes in total. Tempo and song sections are detected for you. Every song is its own strip on the timeline: drag it, overlap it with another song, trim it, set its volume and pull the handles for a fade in, fade out or crossfade. Bluetooth speaker? Tap along with 12 clicks and the program measures its delay and starts the music earlier.

### 🎤 Make karaoke
Load an `.lrc`, `.srt` or `.vtt` file next to your song, or tap along to set the timing yourself.

### ✨ Start with one click
**Automatic show** builds a show from your music. The **Extra** tab has 21 ready-made sequences.

</td>
<td width="50%" valign="top">

### 🎹 Play live
Trigger figures from your keyboard. Change color, size, motion and speed while they run.

### 🔊 Follow any music
Press **Start Live Mode** and the laser reacts to whatever your computer plays, or to the microphone. Bass pulses on the beat, mids set the rotation speed and treble picks the color.

### 🌙 Run the whole evening
Queue your shows with party figures in between, and give the countdown a fixed time. Everything before it stops in time.

### 📱 Use your phone
Scan a QR code and control the evening from your phone. No app needed, only the same wifi. On Windows, the program offers to open the firewall for this one port, for devices on your own network only. Guests get their own code to send short messages, which you approve first.

### ✏️ Draw and write
Type text, draw freehand, open an SVG, or search more than 2,000 icons.

### 🎆 Count down to midnight
Arm a show. It starts by itself and reaches zero exactly at 0:00.

### 🎥 Preview as video
Watch a simulation of your show without the laser, or save it as a video with music.

### 📦 Share a show
Export a show with all its music as one `.lasershow` file, and drop it into the window on another computer.

### 🌍 English or Dutch
Switch the interface with the flags at the top.

</td>
</tr>
</table>

### The timeline

![Timeline with three songs, clock blocks and an emoji library](docs/timeline.png)

### Live mode

![Live mode with party figures, each on its own key](docs/live.png)

### Live music

![Live music mode: a figure that follows the sound, with bass, mids and treble meters](docs/live-music.png)

The laser gets a new loop of images on the beat, about once a second, and repeats it by itself in between. Bluetooth is too slow for more than that.

### 116 emoji, drawn for a laser

![Overview of all 116 emoji as laser lines](docs/emoji.png)

### Little stories, ready to drop in

One click places a whole sequence on your timeline. These are *Storm to rainbow*, *Rocket* and *Clock to midnight*.

![Three ready-made sequences, frame by frame](docs/sequences.png)

## Quick start

**You need:** Windows 10 or 11 with Bluetooth, Edge or Chrome, [Python 3.11 or newer](https://www.python.org/downloads/), and a LightElf TD5322A laser.

1. Click **Code > Download ZIP** and unpack it, or clone the repository.
2. Switch the laser on, and close the LightElf app on your phone. Only one device can be connected at a time.
3. Double-click **`start.bat`**. The first time, it installs what it needs.

The program searches for your laser and connects. No laser nearby? You can still make and edit shows.

<details>
<summary><b>Start it by hand</b></summary>

```bat
py -3 -m venv .venv
.venv\Scripts\python -m pip install -r requirements.txt
.venv\Scripts\python laser_control.py
```

</details>

<details>
<summary><b>Will it work with my laser?</b></summary>

<br>

These projectors are sold under many names. Look for two signs:

- the phone app is called **LightElf**
- the Bluetooth name starts with **`TD5322A`**

Built and tested on *device type 1, version 2*. The program checks this when it connects and refuses other types. For device type 0, look at the [original project](https://github.com/amirldn/lightelf-td5322a-ble-laser-projector).

</details>

### Your first show in one minute

1. Open **Make a show** and click **Choose music...**
2. Click on the timeline to place the marker, then click an image below it.
3. Press <kbd>space</kbd> to play from the marker.
4. Click **Save**. Shows stay on your own computer, in the folder `shows_eigen`.

## Countdown to midnight

<img src="docs/arm.png" alt="The Arm show window, which says when the show starts" width="420" align="right">

The program comes with three countdown shows:

| Show | Starts |
|---|---|
| Short, Dutch | 1 minute before |
| Long, Dutch | 10 minutes before |
| Long, English | 10 minutes before |

1. Open one of them, or your own show.
2. Click **Arm show...** and choose a start time, or let it count down to midnight.
3. Leave the program, the computer and the laser on. Switch off sleep mode.

**Rehearse first.** Choose a moment 15 minutes from now and let the whole show run.

<br clear="right">

## How it works

```mermaid
flowchart LR
    A["🎵 Music and lyrics"] --> B["🎬 Timeline<br/>Edge or Chrome window"]
    C["✏️ Text, emoji, SVG"] --> B
    B --> D["🐍 laser_control.py<br/>plans every command"]
    D -- "Bluetooth LE<br/>20 bytes at a time" --> E["🔦 Laser"]
```

The Python program serves the editor on your own computer only. The browser plays the music. The program sends each image early, so that it appears on the beat.

<details>
<summary><b>Notes for tinkerers</b></summary>

<br>

What we measured on a real TD5322A:

- **Bluetooth is the bottleneck.** Commands go out in packets of 20 bytes, about 30 ms apart. A detailed image takes about a second to send.
- **Order matters.** To go from a moving figure to a drawing, select drawing mode *first* and send the drawing *after* that. The other way around, the laser keeps showing the figure.
- **The laser remembers its last drawing** and flashes it when it returns to drawing mode. The program clears it with an empty drawing.
- **Fewer points flicker less.** Built-in figures and short words look steadier than long sentences.
- **Figure numbers differ from the app.** The previews and names of the line and circle figures were checked one by one with a webcam.

| Command starts with | What it does |
|---|---|
| `B0B1B2B3` | Laser on or off |
| `C0C1C2C3` | Choose a mode |
| `D0D1D2D3` | Play built-in figures with motion |
| `F0F1F2F3` | Send a drawing |

</details>

## Troubleshooting

| Problem | Try this |
|---|---|
| The laser is not found | Close the phone app, unplug the laser for 30 seconds, and restart the program. |
| Blocks are marked red | They do not fit in time and will be skipped. Make them longer, or the image simpler. A list takes you to each one. |
| Text stays away after a figure | Run the test in **Settings > From motion to text** and choose the method that works on your laser. |
| Text flickers | Use fewer letters, or a built-in figure. |
| It is dark between a figure and text | That is normal. The laser needs about two seconds to switch. |

## Safety

> [!CAUTION]
> These projectors can damage eyes, and are often sold without a reliable safety rating.
>
> - Never aim at or across people, animals, vehicles or aircraft.
> - Keep beams at least 3 meters above the floor, everywhere in the room.
> - Never look into the beam, and never point a camera into it.
> - **LASER OFF is not an emergency stop.** Bluetooth can fail. Keep the power plug within reach.

> [!WARNING]
> Shows can flash quickly. Warn guests with photosensitive epilepsy.

You are responsible for following the local rules for laser shows.

## Credits

This project stands on the work of others. Thank you!

| Project | What it gave us | License |
|---|---|---|
| **[amirldn/lightelf-td5322a-ble-laser-projector](https://github.com/amirldn/lightelf-td5322a-ble-laser-projector)** | The foundation: the laser library in `lightelf/`, the sequences and icons in `shows/`, and the figures and English countdown in `figures.json` | MIT |
| **[aderusha/lightelf_laser](https://github.com/aderusha/lightelf_laser)** | First worked out the protocol. Parts of `lightelf/`, the scrolling text, and most previews in `thumbs/` | [MIT](lightelf/LICENSE-lightelf_laser) |
| **[Lucide](https://lucide.dev)** | The searchable icons and many of the emoji, converted to laser lines | [ISC](licenses/LUCIDE.txt) |
| **Hershey fonts** | The single-line letters, by Dr. A. V. Hershey at the U.S. National Bureau of Standards | [Notice](lightelf/fonts/NOTICE.md) |

Written with the help of Claude, an AI assistant by Anthropic.

This project is not affiliated with the maker of the laser or the LightElf app. Music and lyrics are not included; use files you have the right to use.

<p align="center">
  <br>
  Released under the <a href="LICENSE">MIT license</a>.<br>
  <b>Have fun, and keep the beams above everyone's heads.</b> ✨
</p>
